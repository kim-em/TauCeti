/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The central curvature level of a principal bundle over a closed surface

Let $`P \to \Sigma` be a smooth principal $`G`-bundle and let $`L : \mathfrak{g} \to \mathbb{R}` be
a real linear functional invariant under the adjoint action, $`L \circ \operatorname{Ad}(g) = L`.
For a compact connected group these are the functionals on its centre $`\mathfrak{z}`, read through
the {name}`TauCeti.Lie.Ad`-invariant projection $`\mathfrak{g} \to \mathfrak{z}` along
$`[\mathfrak{g}, \mathfrak{g}]`. The central curvature form $`c_L(A) = \langle L, F_A\rangle` of a
connection form $`A` ({name}`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`) is a closed
two-form on the base, gauge invariant, and changes by the exact form $`d \langle L, a\rangle` when
$`A` changes to $`A + a`. This file describes the two-forms that occur as central curvatures when
the base is a closed surface, and their harmonic representative.

*The central degree.* On a closed oriented surface the integral $`\int_{\Sigma} c_L(A)` does not
depend on the connection
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.integralTopForm_curvaturePairing_eq`), and no
metric enters its definition.

*The affine space of central curvatures.* Suppose that some $`\xi \in \mathfrak{g}` fixed by the
adjoint action has $`L \xi = 1`. For a compact connected group and $`L \ne 0` such a $`\xi` exists
in the centre, which the adjoint action fixes and on which $`L` does not vanish identically. Then
the one-form $`\pi^* b \otimes \xi` is tensorial for every one-form $`b` on the base, and adding it
to $`A` adds $`db` to the central curvature. So the central curvatures of the connections on $`P`
are exactly the forms $`c_L(A) + \eta` with $`\eta` exact
({name}`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`): the central
tangent of the curvature map is the space of exact two-forms. On a closed connected oriented surface
the exact two-forms are those of integral zero
({name}`TauCeti.mem_exactForms_iff_integralTopForm_eq_zero`), so, without any metric, a two-form is
the central curvature of some connection exactly when its integral is the central degree of $`P`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_iff`).

*The harmonic central level.* Fix a Riemannian metric on the closed oriented surface. The harmonic
projection of $`c_L(A)` ({name}`TauCeti.harmonicProjectionTop`) is the same for every connection
form
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.harmonicProjectionTop_curvaturePairing_eq`). In
particular it is preserved by the whole gauge group, connected or not, since $`\Phi_u^* A` is again
a connection form. On a connected surface this harmonic form is the constant multiple
$`X_L \operatorname{vol}_{\Sigma}`, with $`X_L = \int_{\Sigma} c_L(A) / \operatorname{area}(\Sigma)`
({name}`TauCeti.coe_harmonicProjectionTop_eq_smul`). A connection whose central curvature is
harmonic (this is the case for Yang–Mills connections) has central curvature exactly this constant
form ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mem_harmonicForms_iff`).
For a compact connected group, letting $`L` run over the functionals on $`\mathfrak{z}` recovers the
constant central curvature $`X_P \otimes \operatorname{vol}_{\Sigma}`, $`X_P \in \mathfrak{z}` being
fixed by the topology of $`P`.

## Main results

All in the namespace {name}`TauCeti.PrincipalBundle.IsConnectionForm`.

* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.integralTopForm_curvaturePairing_eq)}`integralTopForm_curvaturePairing_eq`:
  the central degree $`\int_{\Sigma} c_L(A)` does not depend on $`A`.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_iff)}`exists_curvaturePairing_eq_iff`:
  on a closed connected surface, a two-form is a central curvature exactly when its integral is the
  central degree.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.harmonicProjectionTop_curvaturePairing_eq)}`harmonicProjectionTop_curvaturePairing_eq`:
  the harmonic projection of $`c_L(A)` does not depend on $`A`.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mem_harmonicForms_iff)}`curvaturePairing_mem_harmonicForms_iff`:
  a central curvature is harmonic exactly when it is
  $`(\int_{\Sigma} c_L(A_0) / \operatorname{area}(\Sigma)) \operatorname{vol}_{\Sigma}`, for any
  connection form $`A_0`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central constant curvature of
  Yang–Mills connections over a surface).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the central curvature
  $`X_P \otimes \operatorname{vol}_{\Sigma}` fixed by the topology of the bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] ℝ} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

namespace IsConnectionForm

section General

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The central degree -/

/-- *The central degree does not depend on the connection.* On a compact oriented boundaryless
surface, the integrals of the central curvature forms of any two connection forms agree:
$`\int_{\Sigma} c_L(A) = \int_{\Sigma} c_L(A')`, since the two forms differ by an exact form. -/
theorem integralTopForm_curvaturePairing_eq [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B]
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    integralTopForm o (hA.curvaturePairing hβ hL).val =
      integralTopForm o (hA'.curvaturePairing hβ hL).val := by
  simpa using congrArg (deRhamCohomology.integral o)
    (deRhamCohomology_mk_curvaturePairing_eq (hβ := hβ) (hL := hL) hA hA')

/-! ### The central curvatures on a closed connected surface -/

/-- *A two-form on a closed connected surface is a central curvature exactly when it has the central
degree.* With {lean}`ξ` fixed by the adjoint action and {lean}`L ξ = 1`, a two-form {lean}`φ` is the
central curvature $`c_L(A')` of some connection form $`A'` exactly when
$`\int_{\Sigma} \varphi = \int_{\Sigma} c_L(A)`. -/
theorem exists_curvaturePairing_eq_iff [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B]
    [PreconnectedSpace B] (o : Manifold.Orientation IB B (Fin 2)) {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (hA : IsConnectionForm A) {φ : SmoothForm IB B ℝ 2} :
    (∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'), hA'.curvaturePairing hβ hL = φ) ↔
      integralTopForm o φ.val = integralTopForm o (hA.curvaturePairing hβ hL).val := by
  rw [← sub_eq_zero, ← integralTopForm_sub_of_mem_compactlySupportedForms o
      (by simp [compactlySupportedForms_eq_top]) (by simp [compactlySupportedForms_eq_top]),
    ← mem_exactForms_iff_integralTopForm_eq_zero o, ← exists_curvaturePairing_eq_add_iff hξ hLξ hA,
    add_sub_cancel]

end General

/-! ### Surfaces with a Riemannian metric -/

section Riemannian

variable {n : ℕ} [TopologicalSpace B] [ChartedSpace (CoordinateSpace n) B]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space B] [CompactSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {A A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin 2))

/-- *The harmonic central level does not depend on the connection.* The harmonic projections of
the central curvature forms of any two connection forms agree. In particular the harmonic central
curvature is preserved by every gauge transformation, since $`\Phi_u^* A` is again a connection
form. -/
theorem harmonicProjectionTop_curvaturePairing_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    harmonicProjectionTop o rfl (hA.curvaturePairing hβ hL) =
      harmonicProjectionTop o rfl (hA'.curvaturePairing hβ hL) :=
  (harmonicProjectionTop_eq_harmonicProjectionTop_iff o rfl).2
    (curvaturePairing_sub_mem_exactForms hA hA')

/-- *A harmonic central curvature is the constant central curvature.* On a closed connected oriented
Riemannian surface, the central curvature form of {lean}`A` is harmonic exactly when it is the
constant multiple
$`(\int_{\Sigma} c_L(A_0) / \operatorname{area}(\Sigma)) \operatorname{vol}_{\Sigma}` of the volume
form, for any connection form $`A_0`. -/
theorem curvaturePairing_mem_harmonicForms_iff [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hL ∈ harmonicForms o (rfl : 1 + 1 + 0 = 2) ↔
      (hA.curvaturePairing hβ hL).val =
        (integralTopForm o (hA'.curvaturePairing hβ hL).val /
          integralTopForm o (riemannianVolumeForm o)) • riemannianVolumeForm o := by
  rw [← integralTopForm_curvaturePairing_eq o hA, ← coe_harmonicProjectionTop_eq_smul]
  refine ⟨fun h ↦ by rw [coe_harmonicProjectionTop_of_mem o rfl h], fun h ↦ ?_⟩
  have hc : hA.curvaturePairing hβ hL =
      (harmonicProjectionTop o rfl (hA.curvaturePairing hβ hL) :
        SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2) := Subtype.ext h
  rw [hc]
  exact Submodule.coe_mem _

end Riemannian

end IsConnectionForm

end TauCeti.PrincipalBundle
