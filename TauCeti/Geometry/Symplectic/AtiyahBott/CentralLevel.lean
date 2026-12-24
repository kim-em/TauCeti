/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
public import TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The central level of the Atiyah–Bott momentum map

Let $`P \to \Sigma` be a smooth principal $`K`-bundle over a closed oriented surface whose structure
group $`K` is a compact Lie group, possibly disconnected, with Lie algebra
$`\mathfrak{k} = \mathfrak{z} \oplus [\mathfrak{k}, \mathfrak{k}]`. The Atiyah–Bott momentum map
sends a connection form $`A` to its curvature $`F_A`, paired with the sections $`\xi` of the adjoint
bundle as $`\langle\mu(A), \xi\rangle = \int_{\Sigma} \kappa(F_A, \xi)`
({name}`TauCeti.PrincipalBundle.atiyahBottMoment`). This file describes it on the parallel sections
$`\xi \in H^0(\Sigma; \mathfrak{z}_P)` of the flat bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`, the locally constant sections of the
adjoint bundle, whose one-parameter groups lie in the ineffective kernel of the gauge action.

Against such a $`\xi` only the central part of a two-form counts
({name}`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`), and the exact central two-forms
pair to zero with it
({name}`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`).
Hence every form $`\eta` of the central-curvature level
({name}`TauCeti.PrincipalBundle.adCenterCurvatureLevel`) pairs with $`\xi` as the curvature does,
$`\int_{\Sigma} \kappa(\eta, \xi) = \langle\mu(A), \xi\rangle`
({forward (full := TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel)}`integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel`
in {name}`TauCeti.PrincipalBundle`). So $`\langle\mu(A), \xi\rangle` does not depend on the
connection
({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`), and it
vanishes when the central curvature class does
({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero`),
in particular when $`P` carries a flat connection
({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`).

The choice of the harmonic representative of the central class, which needs a metric on $`\Sigma`,
is not made here.

## Main results

* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`: on
  $`H^0(\Sigma; \mathfrak{z}_P)` the Atiyah–Bott momentum map does not depend on the connection.
* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`: if
  $`P` carries a flat connection, the Atiyah–Bott momentum map vanishes on
  $`H^0(\Sigma; \mathfrak{z}_P)`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central part of the curvature fixed
  by the topology of the bundle).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the central curvature
  $`X_P \otimes \operatorname{vol}_{\Sigma}` fixed by the topology of the bundle, and the pairing of
  $`H^2` with $`H^0`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *Against $`H^0(\Sigma; \mathfrak{z}_P)`, the central-curvature level pairs as the curvature*:
for {lean}`η` in the level through {lean}`A` and $`\xi \in H^0(\Sigma; \mathfrak{z}_P)`,
$`\int_{\Sigma} \kappa(\eta, \xi) = \langle\mu(A), \xi\rangle`. -/
theorem integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel
    (hA : IsConnectionForm A) {η : adTensorialForms G P IB IG 2}
    (hη : η ∈ adCenterCurvatureLevel hβ hA) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = atiyahBottMoment hκ o hβ hA ξ := by
  have hp := (mem_adCenterClosedForms.1 hξ).1
  have h := integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o
    ((mem_adCenterCurvatureLevel_iff hβ hA).1 hη) hξ
  rw [map_sub, LinearMap.sub_apply, map_sub, adPairing_adCenterProjection_left _ hp,
    adPairing_adCenterProjection_left _ hp, sub_eq_zero] at h
  rw [h, atiyahBottMoment_apply, SmoothForm.integralTopFormₗ_apply]

/-- *On $`H^0(\Sigma; \mathfrak{z}_P)` the Atiyah–Bott momentum map does not depend on the
connection*: $`\langle\mu(A'), \xi\rangle = \langle\mu(A), \xi\rangle` for any two connection forms
and every parallel section {lean}`ξ` of $`\mathfrak{z}_P`. -/
theorem atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA' ξ = atiyahBottMoment hκ o hβ hA ξ := by
  rw [atiyahBottMoment_apply, ← SmoothForm.integralTopFormₗ_apply]
  exact integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel hκ o hβ hA
    (adCurvature_mem_adCenterCurvatureLevel hβ hA hA') hξ

/-- *The Atiyah–Bott momentum map vanishes on $`H^0(\Sigma; \mathfrak{z}_P)` when the central
curvature class does*: if $`[F^{\mathfrak{z}}_A] = 0` in $`H^2(\Sigma; \mathfrak{z}_P)`, then
$`\langle\mu(A), \xi\rangle = 0` for every parallel section {lean}`ξ` of $`\mathfrak{z}_P`. -/
theorem atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero
    (hA : IsConnectionForm A) (hc : adCenterCurvatureClass hβ hA = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ = 0 := by
  rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff] at hc
  rw [atiyahBottMoment_apply, ← SmoothForm.integralTopFormₗ_apply,
    ← adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hξ).1]
  exact integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o hc hξ

/-- *If {lean}`P` carries a flat connection, the Atiyah–Bott momentum map vanishes on
$`H^0(\Sigma; \mathfrak{z}_P)`*: if some connection form {lean}`A'` is flat, then
$`\langle\mu(A), \xi\rangle = 0` for every connection form {lean}`A` and every parallel section
{lean}`ξ` of $`\mathfrak{z}_P`. -/
theorem atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ = 0 :=
  atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero hκ o hβ hA
    (adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero hβ hA hA' hflat) hξ

end TauCeti.PrincipalBundle
