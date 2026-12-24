/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The second cohomology of the deformation complex

Let $`A` be a connection form on a smooth principal $`G`-bundle $`P \to B`. Its covariant
derivatives form the deformation sequence
$`\Omega^0(B; \operatorname{ad} P) \to \Omega^1(B; \operatorname{ad} P) \to \Omega^2(B; \operatorname{ad} P)`,
$`\xi \mapsto d_A \xi`, $`b \mapsto d_A b`. This file defines, for every connection form, the
cokernel of its second map

$`H^2_A(B; \operatorname{ad} P) = \Omega^2(B; \operatorname{ad} P) / \operatorname{im}(d_A : \Omega^1 \to \Omega^2)`

({forward}`TauCeti.PrincipalBundle.adCohomologyTwo`). Since $`d/dt F_{A + t b} = d_A b` at $`t = 0`
({name}`TauCeti.PrincipalBundle.adCurvature_add_smul`), it is the cokernel of the differential at
$`A` of the curvature $`A \mapsto F_A`, the Atiyah–Bott momentum map. A gauge transformation $`u`
induces an isomorphism $`H^2_A \simeq H^2_{\Phi_u^* A}`
({forward}`TauCeti.PrincipalBundle.adCohomologyTwo.gaugeEquiv`), because pulling back along its
automorphism $`\Phi_u` intertwines $`d_A` and $`d_{\Phi_u^* A}`
({name}`TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`).

*When $`H^2_A` is a cohomology group.* The square of the covariant derivative is the bracket with
the curvature, $`d_A(d_A \xi) = [F_A, \xi]`
({name}`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`), so the deformation sequence
is a complex exactly when $`F_A` acts trivially on $`\operatorname{ad}(P)`, that is, when the
connection that $`A` induces on $`\operatorname{ad}(P)` is flat: for instance when $`A` is flat
({name}`TauCeti.PrincipalBundle.adCovariantExtDeriv_comp_adCovariantDeriv`), or when $`G` is
commutative. In that case, over a surface, where $`\Omega^3(B; \operatorname{ad} P) = 0`, $`H^2_A`
is the second cohomology of the twisted de Rham complex of the flat bundle $`\operatorname{ad}(P)`,
the space $`H^2_A` of Atiyah–Bott and Huebschmann. No flatness is assumed in the definition: for a
general connection form $`H^2_A` is the cokernel of $`d_A`, which is a cohomology group only when
the induced connection on $`\operatorname{ad}(P)` is flat.

*Convention over bases that are not surfaces.* The covariant derivatives are set up only in degrees
zero and one, so over a base of higher dimension $`H^2_A` is the cokernel of the linearised
curvature, in which the two-forms need not be closed. When the connection induced on
$`\operatorname{ad}(P)` is flat, it contains the second cohomology of the full twisted de Rham
complex, as the classes of the two-forms $`c` with $`d_A c = 0`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adCohomologyTwo` hβ hA: the second cohomology
  $`H^2_A(B; \operatorname{ad} P)`, the tensorial two-forms modulo the covariant derivatives of
  tensorial one-forms.
* {forward}`TauCeti.PrincipalBundle.adCohomologyTwo.mk` hβ hA: the class of a tensorial two-form.
* {forward}`TauCeti.PrincipalBundle.adCohomologyTwo.gaugeEquiv` hA u: the isomorphism of second
  cohomologies induced by a gauge transformation.

## Main results

* {forward}`TauCeti.PrincipalBundle.map_gaugePullbackEquiv_range_adCovariantExtDeriv`: a gauge
  transformation maps the image of $`d_A` on tensorial one-forms onto that of $`d_{\Phi_u^* A}`.
* {forward}`TauCeti.PrincipalBundle.adCohomologyTwo.mk_eq_zero_iff`: a tensorial two-form has zero
  class exactly when it is $`d_A b` for a tensorial one-form $`b`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the cohomology
  $`H^*_A(\Sigma; \operatorname{ad} P)` of a flat connection on a surface).
-/

public section

noncomputable section

open Bundle Function Manifold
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
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A gauge transformation maps the covariant derivatives $`d_A b` of tensorial one-forms, the image
of $`d_A`, onto those for $`\Phi_u^* A`. -/
theorem map_gaugePullbackEquiv_range_adCovariantExtDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.range (adCovariantExtDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 2) u : adTensorialForms G P IB IG 2 →ₗ[ℝ] _) =
      LinearMap.range (adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_range_of_intertwine (gaugePullbackEquiv u) _ _ _ fun b ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantExtDeriv]

/-- The *second cohomology* $`H^2_A(B; \operatorname{ad} P)` of a connection form {lean}`A`, defined
for every connection form as the cokernel of the differential $`b \mapsto d_A b` of the curvature at
{lean}`A`: the tensorial two-forms modulo the covariant derivatives $`d_A b` of tensorial one-forms.
When the connection that {lean}`A` induces on $`\operatorname{ad}(P)` is flat and the base is a
surface, it is the second cohomology of the twisted de Rham complex of $`\operatorname{ad}(P)`; over
a base of higher dimension it is the cokernel of the linearised curvature, in which the two-forms
need not be closed. -/
abbrev adCohomologyTwo (hA : IsConnectionForm A) : Type _ :=
  adTensorialForms G P IB IG 2 ⧸ LinearMap.range (adCovariantExtDeriv hβ hA)

/-- The additive group structure of $`H^2_A(B; \operatorname{ad} P)`, the one of a quotient module.
Recorded as an instance, as for {name}`TauCeti.PrincipalBundle.adCohomologyOne`. -/
instance (hA : IsConnectionForm A) : AddCommGroup (adCohomologyTwo hβ hA) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of $`H^2_A(B; \operatorname{ad} P)`, the one of a quotient
module. -/
instance (hA : IsConnectionForm A) : Module ℝ (adCohomologyTwo hβ hA) :=
  Submodule.Quotient.module _

namespace adCohomologyTwo

/-- The *class* in $`H^2_A(B; \operatorname{ad} P)` of a tensorial two-form. -/
def mk (hA : IsConnectionForm A) : adTensorialForms G P IB IG 2 →ₗ[ℝ] adCohomologyTwo hβ hA :=
  Submodule.mkQ _

theorem mk_apply (hA : IsConnectionForm A) (c : adTensorialForms G P IB IG 2) :
    mk hβ hA c = Submodule.Quotient.mk c :=
  (rfl)

/-- Every class in $`H^2_A(B; \operatorname{ad} P)` is represented by a tensorial two-form. -/
theorem mk_surjective (hA : IsConnectionForm A) : Surjective (mk hβ hA) :=
  Submodule.mkQ_surjective _

/-- A tensorial two-form has zero class exactly when it is the covariant derivative $`d_A b` of a
tensorial one-form $`b`. -/
@[simp]
theorem mk_eq_zero_iff (hA : IsConnectionForm A) (c : adTensorialForms G P IB IG 2) :
    mk hβ hA c = 0 ↔ ∃ b, adCovariantExtDeriv hβ hA b = c := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- The class of a covariant derivative $`d_A b` is zero. -/
theorem mk_adCovariantExtDeriv (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    mk hβ hA (adCovariantExtDeriv hβ hA b) = 0 :=
  (mk_eq_zero_iff hβ hA _).2 ⟨b, rfl⟩

/-- Two tensorial two-forms have the same class exactly when they differ by a covariant derivative
$`d_A b`. -/
theorem mk_eq_mk_iff (hA : IsConnectionForm A) (c c' : adTensorialForms G P IB IG 2) :
    mk hβ hA c = mk hβ hA c' ↔ ∃ b, adCovariantExtDeriv hβ hA b = c - c' := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The *isomorphism of second cohomologies induced by a gauge transformation* {lean}`u`: pulling
back along $`\Phi_u` maps $`H^2_A(B; \operatorname{ad} P)` isomorphically onto
$`H^2_{\Phi_u^* A}(B; \operatorname{ad} P)`. -/
def gaugeEquiv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] adCohomologyTwo hβ (hA.mpullback_gaugeMap u.property) :=
  Submodule.Quotient.equiv _ _ (gaugePullbackEquiv u)
    (map_gaugePullbackEquiv_range_adCovariantExtDeriv hβ hA u)

@[simp]
theorem gaugeEquiv_mk (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (c : adTensorialForms G P IB IG 2) :
    gaugeEquiv hβ hA u (mk hβ hA c) =
      mk hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u c) := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, gaugePullbackEquiv_apply]

end adCohomologyTwo

end TauCeti.PrincipalBundle
