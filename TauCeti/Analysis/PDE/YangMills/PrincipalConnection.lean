/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.LieAlgebraValued
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.MaurerCartan.Unitary.ClosedSubgroup
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal-bundle comparison for smooth matrix gauge fields

On an open subset $`X` of a real normed space $`E`, the pointwise gauge calculus of
{module}`TauCeti.Analysis.PDE.YangMills.GaugeIdentities` represents a gauge field for a closed
subgroup $`G \le U(n)` by a smooth $`\mathfrak{g}`-valued one-form
$`A \colon E \to (\text{continuous } \mathbb{R}\text{-linear maps } E \to \operatorname{Matrix}(n, n, \Bbbk))`
(where $`\mathfrak{g}` =
{name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix")}`ClosedSubgroup.matrixLieAlgebra` of
$`G`), its curvature by $`F[A]_{vw} = \partial_v A_w - \partial_w A_v + [A_v, A_w]`
({name}`TauCeti.connectionCurvature`), and the action of a smooth $`G`-valued gauge transformation
{forward_lean (ns := ClosedSubgroup)}`(O : E → Matrix n n 𝕜)` by
$`O\cdot A = \operatorname{Ad}(O) A - (\partial O) O^{-1}` ({name}`TauCeti.gaugeAction`).

This file specializes the trivial principal-bundle connection and gauge APIs of
{module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial` and
{module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`
({name}`TauCeti.PrincipalBundle.unitSectionConnectionForm`,
{name}`TauCeti.PrincipalBundle.trivialGauge`,
{name}`TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm`,
{name (full := TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`,
and
{name (full := TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply)}`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`)
via {name}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, identifying the coordinate gauge
calculus with the intrinsic geometry of principal connections on {forward_lean}`Bundle.Trivial X G`:

* $`A` determines a smooth {name}`GroupLieAlgebra`$`(IG, G)`-valued one-form
  {forward}`ClosedSubgroup.smoothPotentialForm` on $`X` (whose pushforward along the differential of
  the matrix inclusion at $`1` is {name}`TauCeti.smoothOneFormOfContDiffOn` applied to $`hA`,
  {forward}`ClosedSubgroup.mapCoeff_matrixInclusionDeriv_smoothPotentialForm`), and hence a
  connection {forward}`ClosedSubgroup.principalConnectionForm` on {forward_lean}`Bundle.Trivial X G`
  ({forward}`ClosedSubgroup.isConnectionForm_principalConnectionForm`), defined as
  {name (full := TauCeti.PrincipalBundle.unitSectionConnectionForm)}`PrincipalBundle.unitSectionConnectionForm`
  of {forward (full := ClosedSubgroup.smoothPotentialForm)}`smoothPotentialForm` applied to $`hA`
  and $`hAmem`.
* Pulling {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm` back
  along the canonical unit section $`x \mapsto (x, 1)` recovers $`A` under
  {name}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, and this uniquely characterizes
  {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm` among
  principal connections on {forward_lean}`Bundle.Trivial X G`
  ({forward (full := TauCeti.PrincipalBundle.IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq)}`IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`).
* By naturality of {name (full := TauCeti.gaugeCurvature)}`gaugeCurvature` under coefficient maps
  ({name}`TauCeti.mapCoeff_gaugeCurvature`), pulling the principal curvature of
  {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm`, computed with
  {name}`GroupLieAlgebra.bracketCLM`, back along the unit section recovers
  $`\operatorname{connectionCurvature}(\mathbb{R}, A)`
  ({forward}`ClosedSubgroup.mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply`).
* A smooth $`G`-valued map $`O` on $`X` lifts via {name}`ClosedSubgroup.liftOfMemOn` to a gauge
  transformation $`u` in the gauge group
  {name (full := TauCeti.PrincipalBundle.gaugeGroup)}`PrincipalBundle.gaugeGroup` of $`G` on
  {forward_lean}`Bundle.Trivial X G` ({forward}`ClosedSubgroup.principalGaugeOfContDiffOn`, defined
  as {name (full := TauCeti.PrincipalBundle.trivialGauge)}`PrincipalBundle.trivialGauge` of the
  lift) whose left action $`(\Phi_{u^{-1}})^*` sends the principal connection of $`A` to that of
  $`O\cdot A` ({forward}`ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`), acts on
  the unit-section potential by $`A \mapsto O\cdot A`
  ({forward}`ClosedSubgroup.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply`),
  and conjugates the unit-section curvature by $`\operatorname{Ad}(O)`
  ({forward (full := ClosedSubgroup.mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply)}`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply`).

Derivatives of matrix-valued maps use the $`L^\infty` operator norm (the scoped instances of the
namespace Matrix.Norms.Operator), whose topology is {name}`Matrix.linftyOpTopologicalSpace`,
matching the canonical Lie-group structure on $`G`.

## Main definitions

* {forward}`ClosedSubgroup.smoothPotentialForm`: the smooth {name}`GroupLieAlgebra`$`(IG, G)`-valued
  one-form on $`X` corresponding to a smooth
  {name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix")}`ClosedSubgroup.matrixLieAlgebra`
  of $`G`-valued potential $`A`.
* {forward}`ClosedSubgroup.principalConnectionForm`: the principal connection form on
  {forward_lean}`Bundle.Trivial X G` determined by $`A`.
* {forward}`ClosedSubgroup.principalGaugeOfContDiffOn`: lifts a smooth $`G`-valued matrix map $`O`
  on $`X` to an element of the gauge group
  {name (full := TauCeti.PrincipalBundle.gaugeGroup)}`PrincipalBundle.gaugeGroup` of $`G` on
  {forward_lean}`Bundle.Trivial X G`.

## Main results

* {forward}`ClosedSubgroup.mapCoeff_matrixInclusionDeriv_smoothPotentialForm`: mapping
  {forward (full := ClosedSubgroup.smoothPotentialForm)}`smoothPotentialForm` along the differential
  of the matrix inclusion at $`1` recovers {name}`TauCeti.smoothOneFormOfContDiffOn` applied to
  $`hA`.
* {forward}`ClosedSubgroup.isConnectionForm_principalConnectionForm`:
  {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm` is a principal
  connection form on {forward_lean}`Bundle.Trivial X G`.
* {forward (full := ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm)}`coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm`:
  its local potential in the section $`x \mapsto (x, 1)` is $`A`.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq)}`IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`:
  a principal connection on {forward_lean}`Bundle.Trivial X G` whose unit-section potential reads as
  $`A` equals {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm`.
* {forward}`ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm`:
  the exterior derivative of
  {forward (full := ClosedSubgroup.smoothPotentialForm)}`smoothPotentialForm` reads as
  $`\partial_v A_w - \partial_w A_v`.
* {forward}`ClosedSubgroup.mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply`: the
  curvature of {forward (full := ClosedSubgroup.principalConnectionForm)}`principalConnectionForm`
  in the unit section is $`\operatorname{connectionCurvature}(\mathbb{R}, A)`.
* {forward}`ClosedSubgroup.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply`:
  the gauge transformation $`u` =
  {forward (full := ClosedSubgroup.principalGaugeOfContDiffOn)}`principalGaugeOfContDiffOn` acts on
  the unit-section potential by $`A \mapsto O\cdot A`.
* {forward}`ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`: $`(\Phi_{u^{-1}})^*`
  maps the principal connection of $`A` to the principal connection of $`O\cdot A`.
* {forward (full := ClosedSubgroup.mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply)}`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply`:
  $`(\Phi_{u^{-1}})^*` conjugates the unit-section curvature by $`\operatorname{Ad}(O)`.

## References

* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, Sections 1 and 5.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set TopologicalSpace TauCeti TauCeti.Lie
open TauCeti.ManifoldTotalSpace (contMDiff_unitSection unitSection)
open scoped ContDiff Manifold Matrix.Norms.Operator Ring Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- Expanding the concrete submodule here keeps typeclass search on its induced normed-space
-- instances. Searching through `ClosedSubgroup.modelSpace` exhausts the instance budget.
local notation "ModelSpace(" G ", " n ", " 𝕜 ")" =>
  LieSubalgebra.toSubmodule
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (ClosedSubgroup.toGL G))

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- The normed group structure of the model space, fixed to the {name}`Submodule` instance that
{name}`ClosedSubgroup.instLieGroup` and the other upstream declarations use. -/
local instance instNormedAddCommGroupModelSpace : NormedAddCommGroup ModelSpace(G, n, 𝕜) :=
  Submodule.normedAddCommGroup _

/-- The real normed-space structure of the model space, stated directly since instance search for
it exhausts its budget. -/
local instance instNormedSpaceModelSpace : NormedSpace ℝ ModelSpace(G, n, 𝕜) :=
  Submodule.normedSpace _

/-! ### Smooth local potential and principal connection form -/

/-- A chosen continuous real-linear retraction from {lean}`Matrix n n 𝕜` onto
{name}`GroupLieAlgebra`$`(IG, G)`, used privately to transport smoothness of
{lean}`G.matrixLieAlgebra`-valued one-forms. -/
private def matrixLieAlgebraRetraction :
    Matrix n n 𝕜 →L[ℝ]
      ModelSpace(G, n, 𝕜) :=
  (G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap.comp
    (G.matrixLieAlgebra.toSubmodule.projectionOnto _
      (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec)).toContinuousLinearMap

private theorem matrixLieAlgebraRetraction_apply_of_mem {M : Matrix n n 𝕜}
    (hM : M ∈ G.matrixLieAlgebra) :
    G.matrixLieAlgebraRetraction M =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨M, hM⟩ := by
  -- Unfold the retraction's continuous-linear-map and composition wrappers together. Separate
  -- coercion rewrites infer the product topology on matrices rather than the operator topology.
  change G.groupLieAlgebraEquivMatrixLieAlgebra.symm
      (G.matrixLieAlgebra.toSubmodule.projectionOnto _
        (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec M) = _
  rw [Submodule.projectionOnto_apply_of_mem_left
    (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec hM]

/-- *The smooth {name}`GroupLieAlgebra`$`(IG, G)`-valued one-form* on an open subset
$`X \subseteq E` determined by a smooth {lean}`G.matrixLieAlgebra`-valued potential
{lean}`A : E → E →L[ℝ] Matrix n n 𝕜`. At each $`(x, v)` its value is the canonical preimage of
{lean}`∀ x v, A x v ∈ G.matrixLieAlgebra` under {lean}`G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
def smoothPotentialForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (_hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm 𝓘(ℝ, E) X
      ModelSpace(G, n, 𝕜) 1 :=
  SmoothForm.mapCoeff
    (G := ModelSpace(G, n, 𝕜))
    G.matrixLieAlgebraRetraction (smoothOneFormOfContDiffOn hA)

/-- Pointwise evaluation of {name}`smoothPotentialForm`: at $`(x, v)` it is the canonical preimage
of {lean}`A x v ∈ G.matrixLieAlgebra` under {lean}`G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem smoothPotentialForm_apply {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (x : X) (v : E) :
    (G.smoothPotentialForm hA hAmem).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨A x v, hAmem x x.property v⟩ := by
  rw [smoothPotentialForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    smoothOneFormOfContDiffOn_apply, G.matrixLieAlgebraRetraction_apply_of_mem]

-- At a smooth potential, simp can evaluate the coefficient before expanding the equivalence.
/-- Under {name}`groupLieAlgebraEquivMatrixLieAlgebra`, {name}`smoothPotentialForm` evaluates to
{lean}`A x v`. -/
@[simp high]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((G.smoothPotentialForm hA hAmem).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [G.smoothPotentialForm_apply, LieEquiv.apply_symm_apply]

/-- Pushing {lean}`G.smoothPotentialForm hA hAmem` forward along the differential of the matrix
inclusion at $`1` recovers {lean}`smoothOneFormOfContDiffOn hA`. -/
theorem mapCoeff_matrixInclusionDeriv_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mapCoeff (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv
        (G.smoothPotentialForm hA hAmem) =
      smoothOneFormOfContDiffOn hA := by
  refine SmoothBundleForm.ext_eval₁ fun y u ↦ ?_
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    ← G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply]
  exact (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem y u).trans
    (smoothOneFormOfContDiffOn_apply hA y u).symm

/-- {name}`smoothPotentialForm` depends only on the values of {lean}`A` on {lean}`X`. -/
theorem smoothPotentialForm_congr {X : Opens E} {A A' : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hA' : ContDiffOn ℝ ∞ A' X) (hAmem' : ∀ x ∈ X, ∀ v, A' x v ∈ G.matrixLieAlgebra)
    (heq : ∀ x ∈ X, A x = A' x) :
    G.smoothPotentialForm hA hAmem = G.smoothPotentialForm hA' hAmem' := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦
    G.groupLieAlgebraEquivMatrixLieAlgebra.injective <| Subtype.ext ?_
  exact (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem x v).trans <|
    (congrArg (fun f : E →L[ℝ] Matrix n n 𝕜 ↦ f v) (heq x x.property)).trans <|
      (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA' hAmem' x v).symm

/-- *The principal connection form on {lean}`Bundle.Trivial X G`* associated with a smooth
{lean}`G.matrixLieAlgebra`-valued potential {lean}`A` on an open subset $`X \subseteq E`. -/
def principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, ModelSpace(G, n, 𝕜)))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      ModelSpace(G, n, 𝕜) 1 :=
  PrincipalBundle.unitSectionConnectionForm
    𝓘(ℝ, ModelSpace(G, n, 𝕜))
    G (G.smoothPotentialForm hA hAmem)

/-- {name}`principalConnectionForm` is {name}`PrincipalBundle.unitSectionConnectionForm` of
{lean}`G.smoothPotentialForm hA hAmem`. -/
theorem principalConnectionForm_eq_unitSectionConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    G.principalConnectionForm hA hAmem =
      PrincipalBundle.unitSectionConnectionForm
        𝓘(ℝ, ModelSpace(G, n, 𝕜))
        G (G.smoothPotentialForm hA hAmem) :=
  (rfl)

/-- {lean}`G.principalConnectionForm hA hAmem` is a principal connection form on
{lean}`Bundle.Trivial X G`. -/
theorem isConnectionForm_principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    PrincipalBundle.IsConnectionForm (G.principalConnectionForm hA hAmem) := by
  rw [G.principalConnectionForm_eq_unitSectionConnectionForm]
  exact PrincipalBundle.isConnectionForm_unitSectionConnectionForm _ G
    (G.smoothPotentialForm hA hAmem)

/-- Pulling {name}`principalConnectionForm` back along the unit section $`x \mapsto (x, 1)` yields
{name}`smoothPotentialForm`. -/
@[simp]
theorem mpullback_unitSection_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (G.principalConnectionForm hA hAmem) =
      G.smoothPotentialForm hA hAmem := by
  rw [G.principalConnectionForm_eq_unitSectionConnectionForm]
  exact PrincipalBundle.mpullback_unitSection_unitSectionConnectionForm
    (G.smoothPotentialForm hA hAmem)

/-- *The local potential of {name}`principalConnectionForm` in the section $`x \mapsto (x, 1)` is
{lean}`A`.* -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
          (G.principalConnectionForm hA hAmem)).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [G.mpullback_unitSection_principalConnectionForm,
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm]

/-! ### Curvature comparison -/

/-- Under {name}`groupLieAlgebraEquivMatrixLieAlgebra`, the exterior derivative of
{name}`smoothPotentialForm` equals $`\partial_v A_w - \partial_w A_v`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (mextDeriv (G.smoothPotentialForm hA hAmem).val x ![v, w]) : Matrix n n 𝕜) =
      fderiv ℝ A x v w - fderiv ℝ A x w v := by
  let a := G.smoothPotentialForm hA hAmem
  have hmap :
      RoughForm.mapCoeff (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv a.val =
        (smoothOneFormOfContDiffOn hA).val :=
    (SmoothForm.coe_mapCoeff (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv a).symm.trans
      (congrArg Subtype.val (G.mapCoeff_matrixInclusionDeriv_smoothPotentialForm hA hAmem))
  have hderiv :=
    (mextDeriv_mapCoeff (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv
      (a.isSmoothForm.of_le (by simp))).symm.trans (congrArg mextDeriv hmap)
  rw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    ← RoughForm.mapCoeff_apply (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv,
    hderiv]
  exact mextDeriv_smoothOneFormOfContDiffOn_apply hA x v w

/-- *Curvature of the local potential*: under {name}`groupLieAlgebraEquivMatrixLieAlgebra`, the
principal-bundle curvature formula $`da + \tfrac{1}{2} [a \wedge a]` of
{lean}`G.smoothPotentialForm hA hAmem` (using the canonical Lie bracket
{name}`GroupLieAlgebra.bracketCLM`) equals {lean}`connectionCurvature ℝ A`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((gaugeCurvature
          (𝔨 := ModelSpace(G, n, 𝕜))
          (GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n, 𝕜)) 𝓘(ℝ, ModelSpace(G, n, 𝕜)) G)
          (G.smoothPotentialForm hA hAmem)).val x ![v, w]) : Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  let bracket := GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n, 𝕜)) 𝓘(ℝ, ModelSpace(G, n, 𝕜)) G
  let F := gaugeCurvature (𝔨 := ModelSpace(G, n, 𝕜)) bracket (G.smoothPotentialForm hA hAmem)
  have hbracket (ξ η : ModelSpace(G, n, 𝕜)) :
      G.matrixInclusionDeriv (bracket ξ η) =
        continuousCommutator ℝ (R := Matrix n n 𝕜)
          (G.matrixInclusionDeriv ξ) (G.matrixInclusionDeriv η) := by
    simpa only [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply] using
      G.coe_groupLieAlgebraEquivMatrixLieAlgebra_bracketCLM ξ η
  have hcurv :
      SmoothForm.mapCoeff (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv F =
        gaugeCurvature (continuousCommutator ℝ (R := Matrix n n 𝕜))
          (smoothOneFormOfContDiffOn hA) := by
    exact (mapCoeff_gaugeCurvature (𝔨 := ModelSpace(G, n, 𝕜)) bracket
      (continuousCommutator ℝ (R := Matrix n n 𝕜)) G.matrixInclusionDeriv
      hbracket (G.smoothPotentialForm hA hAmem)).trans
      (congrArg (gaugeCurvature (continuousCommutator ℝ (R := Matrix n n 𝕜)))
        (G.mapCoeff_matrixInclusionDeriv_smoothPotentialForm hA hAmem))
  -- Fold the bracket and curvature into F so the mapCoeff rewrite below matches hcurv.
  change (G.groupLieAlgebraEquivMatrixLieAlgebra (F.val x ![v, w]) : Matrix n n 𝕜) = _
  rw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    ← RoughForm.mapCoeff_apply (F := ModelSpace(G, n, 𝕜)) G.matrixInclusionDeriv F.val x ![v, w],
    ← SmoothForm.coe_mapCoeff, hcurv]
  rw [gaugeCurvature_val (continuousCommutator ℝ (R := Matrix n n 𝕜))
    (fun X Y ↦ by simp [continuousCommutator_apply]) (smoothOneFormOfContDiffOn hA) x v w]
  rw [mextDeriv_smoothOneFormOfContDiffOn_apply, smoothOneFormOfContDiffOn_apply,
    smoothOneFormOfContDiffOn_apply, continuousCommutator_apply, ← Ring.lie_def,
    connectionCurvature_apply]

/-- *The curvature of {name}`principalConnectionForm` in the section $`x \mapsto (x, 1)` is
$`F[A]`.* -/
theorem mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (gaugeCurvature
          (𝔨 := ModelSpace(G, n, 𝕜))
          (GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n, 𝕜)) 𝓘(ℝ, ModelSpace(G, n, 𝕜)) G)
          (G.principalConnectionForm hA hAmem))).val x ![v, w] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨connectionCurvature ℝ A x v w,
          connectionCurvature_mem_matrixLieAlgebra
            (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hAmem) v w⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  dsimp only
  rw [G.principalConnectionForm_eq_unitSectionConnectionForm,
    PrincipalBundle.mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm]
  exact G.coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm hA hAmem x v w

/-! ### Gauge transformation comparison -/

/-- *The principal-bundle gauge transformation* in the gauge group
{name (full := TauCeti.PrincipalBundle.gaugeGroup)}`PrincipalBundle.gaugeGroup` of $`G` on
{forward_lean}`Bundle.Trivial X G` lifted from a smooth {lean}`G`-valued matrix map
{lean}`O : E → Matrix n n 𝕜` on {lean}`X`. -/
def principalGaugeOfContDiffOn {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    PrincipalBundle.gaugeGroup G (Bundle.Trivial X G) 𝓘(ℝ, E)
      𝓘(ℝ, ModelSpace(G, n, 𝕜)) :=
  PrincipalBundle.trivialGauge (G.contMDiff_liftOfMemOn le_rfl hO hOmem)

/-- {name}`principalGaugeOfContDiffOn` is {name}`PrincipalBundle.trivialGauge` of
{lean}`G.liftOfMemOn hOmem`. -/
theorem principalGaugeOfContDiffOn_eq_trivialGauge {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    G.principalGaugeOfContDiffOn hO hOmem =
      PrincipalBundle.trivialGauge (G.contMDiff_liftOfMemOn le_rfl hO hOmem) :=
  (rfl)

/-- Along the unit section $`x \mapsto (x, 1)`, {lean}`G.principalGaugeOfContDiffOn hO hOmem`
evaluates to {lean}`O x`. -/
@[simp]
theorem coe_principalGaugeOfContDiffOn_unitSection {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) :
    (((G.principalGaugeOfContDiffOn hO hOmem).val (unitSection X G x) :
        Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x := by
  rw [G.principalGaugeOfContDiffOn_eq_trivialGauge]
  exact (congrArg (fun g : G ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
    (PrincipalBundle.trivialGauge_apply_unitSection
      (G.contMDiff_liftOfMemOn le_rfl hO hOmem) x)).trans (G.coe_liftOfMemOn hOmem x)

/-- *The gauge transformation $`u = O` acts on the unit-section potential by $`A \mapsto O\cdot A`.*
Pulling {name}`principalConnectionForm` back along the inverse gauge automorphism $`\Phi_{u^{-1}}`
and restricting to the unit section $`x \mapsto (x, 1)` gives {lean}`gaugeAction ℝ O A` under
{name}`groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (SmoothForm.mpullback
          (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
          (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
            (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
          (G.principalConnectionForm hA hAmem))).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨gaugeAction ℝ O A x v,
          gaugeAction_mem_matrixLieAlgebra
            (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hOmem)
            (hAmem x x.property v)⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  dsimp only
  rw [G.principalGaugeOfContDiffOn_eq_trivialGauge,
    G.principalConnectionForm_eq_unitSectionConnectionForm]
  let O' := G.liftOfMemOn hOmem
  have hO' : ContMDiff 𝓘(ℝ, E) _ ∞ O' := G.contMDiff_liftOfMemOn le_rfl hO hOmem
  have htriv :=
    PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
      (G.smoothPotentialForm hA hAmem) hO' x v
  have hdO : mvfderiv 𝓘(ℝ, E)
        (fun y : X ↦ ((O' y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x v =
      fderiv ℝ O (x : E) v := by
    rw [G.coe_comp_liftOfMemOn hOmem, Manifold.mvfderiv_comp_subtype_val]
    exact TauCeti.mvfderiv_eq_fderiv_apply O (x : E) v
  have hinv : star (O x) = (O x)⁻¹ʳ :=
    (G.ringInverse_eq_star_of_mem_image (hOmem x x.property)).symm
  have had := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
    (O' x) ((G.smoothPotentialForm hA hAmem).val x ![v])
  rw [G.coe_liftOfMemOn, G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm,
    hinv] at had
  have hmc : (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (fun y : X ↦ (O' y)⁻¹) hO'.inv
          (leftMaurerCartanForm _ G)).val x ![v]) : Matrix n n 𝕜) =
      -(fderiv ℝ O (x : E) v * (O x)⁻¹ʳ) := by
    rw [SmoothForm.coe_mpullback]
    have h := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm
      ((hO' x).mdifferentiableAt (by simp)) v
    rwa [hdO, G.coe_liftOfMemOn, hinv] at h
  refine (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
    htriv).trans ?_
  refine (congrArg Subtype.val (G.groupLieAlgebraEquivMatrixLieAlgebra.map_add _ _)).trans ?_
  rw [AddMemClass.coe_add]
  exact (congrArg₂ (· + ·) had hmc).trans <| by
    rw [gaugeAction_apply, rightMaurerCartan_apply, sub_eq_add_neg]

open PrincipalBundle in
/-- *Curvature transforms by $`\operatorname{Ad}(O)` under the principal-bundle gauge action*:
pulling back the curvature of $`(\Phi_{u^{-1}})^*` {lean}`G.principalConnectionForm hA hAmem` along
$`x \mapsto (x, 1)` yields {lean}`O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ`. -/
theorem mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v w : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (gaugeCurvature
          (𝔨 := ModelSpace(G, n, 𝕜))
          (GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n, 𝕜)) 𝓘(ℝ, ModelSpace(G, n, 𝕜)) G)
          (SmoothForm.mpullback
            (gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
            (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
              (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
            (G.principalConnectionForm hA hAmem)))).val x ![v, w] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ,
          G.mul_mul_ringInverse_mem_matrixLieAlgebra (hOmem x x.property)
            (connectionCurvature_mem_matrixLieAlgebra
              (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hAmem) v w)⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  dsimp only
  rw [G.principalGaugeOfContDiffOn_eq_trivialGauge,
    G.principalConnectionForm_eq_unitSectionConnectionForm]
  have htriv :=
    mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
      (G.smoothPotentialForm hA hAmem) (G.contMDiff_liftOfMemOn le_rfl hO hOmem) x v w
  let curvature := gaugeCurvature (𝔨 := ModelSpace(G, n, 𝕜))
    (GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n, 𝕜)) 𝓘(ℝ, ModelSpace(G, n, 𝕜)) G)
    (G.smoothPotentialForm hA hAmem)
  have had := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
    (G.liftOfMemOn hOmem x) (curvature.val x ![v, w])
  rw [G.coe_liftOfMemOn, ← G.ringInverse_eq_star_of_mem_image (hOmem x x.property)] at had
  exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
    htriv).trans <| had.trans <|
      congrArg (fun M : Matrix n n 𝕜 ↦ O x * M * (O x)⁻¹ʳ)
        (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm
          hA hAmem x v w)

end ClosedSubgroup

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- *Uniqueness*: any principal connection form on {lean}`Bundle.Trivial X G` whose local potential
in the section $`x \mapsto (x, 1)` reads as {lean}`A` through
{name (full := ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra)}`groupLieAlgebraEquivMatrixLieAlgebra`
equals {lean}`G.principalConnectionForm hA hAmem`. -/
theorem eq_principalConnectionForm_of_mpullback_unitSection_eq
    {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    {φ : SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, ModelSpace(G, n, 𝕜)))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      ModelSpace(G, n, 𝕜) 1}
    (hφ : PrincipalBundle.IsConnectionForm φ)
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hpot : ∀ (x : X) (v : E),
      (G.groupLieAlgebraEquivMatrixLieAlgebra
          ((SmoothForm.mpullback (unitSection X G) contMDiff_unitSection φ).val x ![v]) :
            Matrix n n 𝕜) = A x v) :
    φ = G.principalConnectionForm hA hAmem := by
  rw [G.principalConnectionForm_eq_unitSectionConnectionForm]
  refine hφ.eq_unitSectionConnectionForm_of_mpullback_unitSection_eq ?_
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ G.groupLieAlgebraEquivMatrixLieAlgebra.injective <|
    Subtype.ext ?_
  exact (hpot x v).trans
    (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem x v).symm

end TauCeti.PrincipalBundle.IsConnectionForm

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- *Equality of principal connections under gauge transformation*: pulling back
{lean}`G.principalConnectionForm hA hAmem` along $`\Phi_{u^{-1}}` (for
$`u` = {lean}`G.principalGaugeOfContDiffOn hO hOmem`) gives the principal connection form of
{lean}`gaugeAction ℝ O A`. -/
theorem mpullback_gaugeMap_inv_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
        (G.principalConnectionForm hA hAmem) =
      G.principalConnectionForm
        (contDiffOn_gaugeAction_of_mem_unitary le_rfl X.isOpen hA hO
          fun x hx ↦ G.mem_unitary_of_mem_image (hOmem x hx))
        (fun x hx v ↦ gaugeAction_mem_matrixLieAlgebra
          (Filter.eventually_of_mem (X.isOpen.mem_nhds hx) hOmem) (hAmem x hx v)) := by
  have hisConn : PrincipalBundle.IsConnectionForm
      (SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
        (G.principalConnectionForm hA hAmem)) :=
    (G.isConnectionForm_principalConnectionForm hA hAmem).mpullback_gaugeMap
      (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property
  refine hisConn.eq_principalConnectionForm_of_mpullback_unitSection_eq _ _ fun x v ↦ ?_
  rw [G.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply
      hA hAmem hO hOmem,
    LieEquiv.apply_symm_apply]

end ClosedSubgroup
