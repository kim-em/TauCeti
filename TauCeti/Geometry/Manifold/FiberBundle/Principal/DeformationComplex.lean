/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import scripts.DocRoles

set_option doc.verso true

/-!
# The deformation complex of a flat connection

Let $`A` be a connection form on a smooth principal $`G`-bundle $`P \to B`, with Lie algebra
$`\mathfrak{g}` and bracket $`\beta`. Its covariant derivatives act on the tensorial forms of type
{name}`TauCeti.Lie.Ad`, the forms on $`B` with values in the adjoint bundle $`\operatorname{ad}(P)`:
$`\Omega^0(B; \operatorname{ad} P) \to \Omega^1(B; \operatorname{ad} P) \to \Omega^2(B; \operatorname{ad} P)`,
$`\xi \mapsto d_A \xi`, $`b \mapsto d_A b` ({name}`TauCeti.PrincipalBundle.adCovariantDeriv`,
{name}`TauCeti.PrincipalBundle.adCovariantExtDeriv`). This file shows that they form a complex
exactly as far as the curvature allows, and that the gauge group acts on it.

* *The square of the covariant derivative is the curvature.* $`d_A(d_A \xi) = [F_A, \xi]` on
  tensorial zero-forms ({forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`),
  the descent of {name}`TauCeti.gaugeCovariantExtDeriv_gaugeCovariantDeriv` from the total space. So
  for a flat connection, $`F_A = 0`, the composite vanishes
  ({forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv_comp_adCovariantDeriv`) and
  $`\Omega^0 \to \Omega^1 \to \Omega^2` is a complex, the _deformation complex_ of $`A`. Its
  degree-zero cohomology is the kernel of $`d_A`, the parallel sections of $`\operatorname{ad}(P)`,
  which is the Lie algebra of the stabilizer of $`A` in the gauge group; its first cohomology
  $`H^1_A(B; \operatorname{ad} P) = \ker(d_A : \Omega^1 \to \Omega^2) / \operatorname{im}(d_A : \Omega^0 \to \Omega^1)`
  ({forward}`TauCeti.PrincipalBundle.adCohomologyOne`) is the space of first-order deformations of
  $`A` inside the flat connections, the velocities $`b` with $`d/dt F_{A + t b} = d_A b = 0` at
  $`t = 0` ({name}`TauCeti.PrincipalBundle.adCurvature_add_smul`), modulo the tangent space
  $`im d_A` of the gauge orbit.
* *Gauge naturality.* For a gauge transformation $`u`, pulling back along its automorphism
  $`\Phi_u : x \mapsto x \cdot u(x)` intertwines the covariant derivatives of $`A` and of
  $`\Phi_u^* A`: $`\Phi_u^*(d_A \eta) = d_{\Phi_u^* A}(\Phi_u^* \eta)`
  ({forward}`TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv`,
  {forward}`TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`). Hence $`\Phi_u^*` carries
  the kernels and images of the covariant derivatives of $`A` onto those of $`\Phi_u^* A`, and
  induces a linear isomorphism $`H^1_A \simeq H^1_{\Phi_u^* A}`
  ({forward}`TauCeti.PrincipalBundle.adCohomologyOne.gaugeEquiv`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adCohomologyOne` applied to hβ and hA: the first cohomology
  $`H^1_A(B; \operatorname{ad} P)` of the deformation complex, the closed tensorial one-forms modulo
  the covariant derivatives of tensorial zero-forms.
* {forward}`TauCeti.PrincipalBundle.adCohomologyOne.mk` applied to hβ and hA: the class of a closed
  tensorial one-form.
* {forward}`TauCeti.PrincipalBundle.adCohomologyOne.gaugeEquiv` applied to hA and u: the isomorphism
  of first cohomologies induced by a gauge transformation.

## Main results

* {forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`:
  $`d_A(d_A \xi) = [F_A, \xi]`.
* {forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv_comp_adCovariantDeriv`: $`d_A \circ d_A = 0`
  for a flat connection.
* {forward}`TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv`,
  {forward}`TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`: gauge naturality of the
  covariant derivatives.
* {forward}`TauCeti.PrincipalBundle.map_gaugePullbackEquiv_ker_adCovariantDeriv`,
  {forward}`TauCeti.PrincipalBundle.map_gaugePullbackEquiv_ker_adCovariantExtDeriv`,
  {forward}`TauCeti.PrincipalBundle.map_gaugePullbackEquiv_range_adCovariantDeriv`: a gauge
  transformation maps the parallel sections, the closed one-forms and the exact one-forms of $`A`
  onto those of $`\Phi_u^* A`.
* {forward}`TauCeti.PrincipalBundle.mem_comap_range_adCovariantDeriv_iff` and
  {forward}`TauCeti.PrincipalBundle.adCohomologyOne.mk_eq_zero_iff`: a closed one-form lies in the
  quotiented submodule, equivalently has zero class, exactly when it is $`d_A \xi` for a section
  $`\xi` of $`\operatorname{ad}(P)`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke Math. J. 80
  (1995), §1.2 (the cohomology $`H^*_A(\Sigma; \operatorname{ad} P)` of a flat connection on a
  surface).
* I. Kolář, P. W. Michor and J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, Theorem 11.15 ($`d_\nabla^2 = \rho_*(F) \wedge \cdot`).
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

/-! ### The square of the covariant derivative -/

/-- *The square of the covariant derivative is the curvature*: for a connection form {lean}`A` and a
tensorial zero-form {lean}`ξ`, a section of the adjoint bundle, $`d_A(d_A \xi) = [F_A, \xi]`. -/
theorem adCovariantExtDeriv_adCovariantDeriv (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    adCovariantExtDeriv hβ hA (adCovariantDeriv hβ hA ξ) = adBracket hβ (adCurvature hβ hA) ξ := by
  -- The Leibniz form of the Jacobi identity, read through the bilinear map `β`.
  have hJ (a b c : GroupLieAlgebra IG G) : β a (β b c) = β (β a b) c + β b (β a c) := by
    rw [hβ b c, hβ a b, hβ a c, hβ, hβ, hβ]
    exact leibniz_lie a b c
  refine Subtype.ext ?_
  rw [coe_adCovariantExtDeriv, coe_adCovariantDeriv, coe_adBracket, coe_adCurvature]
  exact gaugeCovariantExtDeriv_gaugeCovariantDeriv β (Lie.skew_of_eq_lie hβ) hJ A ξ

/-- *The deformation complex of a flat connection*: if $`F_A = 0`, then $`d_A \circ d_A = 0` on the
sections of the adjoint bundle. -/
theorem adCovariantExtDeriv_comp_adCovariantDeriv (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) :
    adCovariantExtDeriv hβ hA ∘ₗ adCovariantDeriv hβ hA = 0 := by
  have h0 : adCurvature hβ hA = 0 := Subtype.ext (by rw [coe_adCurvature, hF, Submodule.coe_zero])
  refine LinearMap.ext fun ξ ↦ ?_
  rw [LinearMap.comp_apply, adCovariantExtDeriv_adCovariantDeriv, h0, map_zero,
    LinearMap.zero_apply]

/-- For a flat connection, the covariant derivative of a section of the adjoint bundle is closed:
$`d_A(d_A \xi) = 0`. -/
theorem adCovariantDeriv_mem_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (ξ : adTensorialForms G P IB IG 0) :
    adCovariantDeriv hβ hA ξ ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) :=
  LinearMap.mem_ker.2 (LinearMap.congr_fun (adCovariantExtDeriv_comp_adCovariantDeriv hβ hA hF) ξ)

/-- For a flat connection, the exact tensorial one-forms are closed: $`im d_A \le \ker d_A`. -/
theorem range_adCovariantDeriv_le_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) :
    LinearMap.range (adCovariantDeriv hβ hA) ≤ LinearMap.ker (adCovariantExtDeriv hβ hA) :=
  LinearMap.range_le_ker_iff.2 (adCovariantExtDeriv_comp_adCovariantDeriv hβ hA hF)

/-! ### Gauge naturality -/

section Gauge

omit [IB.Boundaryless] in
/-- *The covariant derivative is gauge natural*: $`\Phi_u^*(d_A \xi) = d_{\Phi_u^* A}(\Phi_u^* \xi)`
for a section {lean}`ξ` of the adjoint bundle. -/
theorem gaugePullback_adCovariantDeriv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (adCovariantDeriv hβ hA ξ) =
      adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantDeriv, coe_adCovariantDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantDeriv β _ _ A ξ

/-- *The covariant exterior derivative is gauge natural*:
$`\Phi_u^*(d_A b) = d_{\Phi_u^* A}(\Phi_u^* b)` for a tensorial one-form {lean}`b`. -/
theorem gaugePullback_adCovariantExtDeriv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (b : adTensorialForms G P IB IG 1) :
    gaugePullback u (adCovariantExtDeriv hβ hA b) =
      adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u b) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantExtDeriv β _ _ A b

omit [IB.Boundaryless] in
/-- A gauge transformation maps a parallel section of the adjoint bundle for {lean}`A` to a parallel
one for $`\Phi_u^* A`: if $`d_A \xi = 0`, then
$`d_{\Phi_u^* A}(\Phi_u^* \xi) = \Phi_u^*(d_A \xi) = 0`. -/
theorem gaugePullback_mem_ker_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA)) :
    gaugePullback u ξ ∈ LinearMap.ker (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) := by
  rw [LinearMap.mem_ker, ← gaugePullback_adCovariantDeriv hβ hA, LinearMap.mem_ker.1 hξ, map_zero]

/-- A gauge transformation maps a closed tensorial one-form for {lean}`A` to a closed one for
$`\Phi_u^* A`: if $`d_A b = 0`, then $`d_{\Phi_u^* A}(\Phi_u^* b) = \Phi_u^*(d_A b) = 0`. -/
theorem gaugePullback_mem_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {b : adTensorialForms G P IB IG 1}
    (hb : b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    gaugePullback u b ∈
      LinearMap.ker (adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property)) := by
  rw [LinearMap.mem_ker, ← gaugePullback_adCovariantExtDeriv hβ hA, LinearMap.mem_ker.1 hb,
    map_zero]

omit [IB.Boundaryless] in
/-- A gauge transformation maps the parallel sections of the adjoint bundle for {lean}`A`, the
kernel of $`d_A`, onto those for $`\Phi_u^* A`. -/
theorem map_gaugePullbackEquiv_ker_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.ker (adCovariantDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 0) u : adTensorialForms G P IB IG 0 →ₗ[ℝ] _) =
      LinearMap.ker (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_ker_of_intertwine _ (gaugePullbackEquiv u) _ _ fun η ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantDeriv]

/-- A gauge transformation maps the closed tensorial one-forms for {lean}`A`, the kernel of $`d_A`,
onto those for $`\Phi_u^* A`. -/
theorem map_gaugePullbackEquiv_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.ker (adCovariantExtDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 1) u : adTensorialForms G P IB IG 1 →ₗ[ℝ] _) =
      LinearMap.ker (adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_ker_of_intertwine _ (gaugePullbackEquiv u) _ _ fun η ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantExtDeriv]

omit [IB.Boundaryless] in
/-- A gauge transformation maps the exact tensorial one-forms for {lean}`A`, the image of $`d_A`,
onto those for $`\Phi_u^* A`. -/
theorem map_gaugePullbackEquiv_range_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.range (adCovariantDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 1) u : adTensorialForms G P IB IG 1 →ₗ[ℝ] _) =
      LinearMap.range (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_range_of_intertwine (gaugePullbackEquiv u) _ _ _ fun ξ ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantDeriv]

end Gauge

/-! ### The first cohomology -/

/-- The *first cohomology* $`H^1_A(B; \operatorname{ad} P)` of the deformation complex of a
connection form {lean}`A`: the tensorial one-forms $`b` with $`d_A b = 0` modulo the covariant
derivatives $`d_A \xi` of tensorial zero-forms. For a flat connection the second are among the first
({name}`TauCeti.PrincipalBundle.range_adCovariantDeriv_le_ker_adCovariantExtDeriv`), and this is the
space of first-order deformations of {lean}`A` among flat connections modulo the infinitesimal gauge
action. -/
abbrev adCohomologyOne (hA : IsConnectionForm A) : Type _ :=
  LinearMap.ker (adCovariantExtDeriv hβ hA) ⧸
    (LinearMap.range (adCovariantDeriv hβ hA)).comap
      (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype

/-- A closed tensorial one-form {lean}`b` lies in the submodule quotiented out by
{name}`TauCeti.PrincipalBundle.adCohomologyOne` exactly when it is the covariant derivative
$`d_A \xi` of a section $`\xi` of the adjoint bundle. -/
theorem mem_comap_range_adCovariantDeriv_iff (hA : IsConnectionForm A)
    {b : LinearMap.ker (adCovariantExtDeriv hβ hA)} :
    b ∈ (LinearMap.range (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = b := by
  rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]

/-- The additive group structure of $`H^1_A(B; \operatorname{ad} P)`, the one of a quotient module.
Recorded as an instance because finding it through the quotient of the kernel exhausts the typeclass
budget. -/
instance (hA : IsConnectionForm A) : AddCommGroup (adCohomologyOne hβ hA) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of $`H^1_A(B; \operatorname{ad} P)`, the one of a quotient
module. -/
instance (hA : IsConnectionForm A) : Module ℝ (adCohomologyOne hβ hA) :=
  Submodule.Quotient.module _

namespace adCohomologyOne

/-- The *class* in $`H^1_A(B; \operatorname{ad} P)` of a tensorial one-form $`b` with $`d_A b = 0`.
-/
def mk (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.mkQ _

theorem mk_apply (hA : IsConnectionForm A) (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA b = Submodule.Quotient.mk b :=
  (rfl)

/-- Every class in $`H^1_A(B; \operatorname{ad} P)` is represented by a closed tensorial one-form.
-/
theorem mk_surjective (hA : IsConnectionForm A) : Surjective (mk hβ hA) :=
  Submodule.mkQ_surjective _

/-- A closed tensorial one-form has zero class exactly when it is the covariant derivative
$`d_A \xi` of a section $`\xi` of the adjoint bundle. -/
@[simp]
theorem mk_eq_zero_iff (hA : IsConnectionForm A) (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA b = 0 ↔ ∃ ξ, adCovariantDeriv hβ hA ξ = b := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, mem_comap_range_adCovariantDeriv_iff]

/-- For a flat connection, the class of a covariant derivative $`d_A \xi` is zero. -/
theorem mk_adCovariantDeriv (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (ξ : adTensorialForms G P IB IG 0) :
    mk hβ hA ⟨adCovariantDeriv hβ hA ξ, adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ =
      0 :=
  (mk_eq_zero_iff hβ hA _).2 ⟨ξ, rfl⟩

/-- Two closed tensorial one-forms have the same class exactly when they differ by a covariant
derivative $`d_A \xi`. -/
theorem mk_eq_mk_iff (hA : IsConnectionForm A) (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA a = mk hβ hA b ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = (a : adTensorialForms G P IB IG 1) - b := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- The *isomorphism of first cohomologies induced by a gauge transformation* {lean}`u`: pulling
back along $`\Phi_u` maps $`H^1_A(B; \operatorname{ad} P)` isomorphically onto
$`H^1_{\Phi_u^* A}(B; \operatorname{ad} P)`. -/
def gaugeEquiv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    adCohomologyOne hβ hA ≃ₗ[ℝ] adCohomologyOne hβ (hA.mpullback_gaugeMap u.property) :=
  Submodule.Quotient.equiv _ _
    ((gaugePullbackEquiv u).ofSubmodules _ _
      (map_gaugePullbackEquiv_ker_adCovariantExtDeriv hβ hA u)) <| by
      ext ⟨η, hη⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply,
        ← map_gaugePullbackEquiv_range_adCovariantDeriv hβ hA u, Submodule.mem_map_equiv]

@[simp]
theorem gaugeEquiv_mk (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    gaugeEquiv hβ hA u (mk hβ hA b) =
      mk hβ (hA.mpullback_gaugeMap u.property)
        ⟨gaugePullback u b, gaugePullback_mem_ker_adCovariantExtDeriv hβ hA u b.property⟩ := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  ext1
  simp

end adCohomologyOne

end TauCeti.PrincipalBundle
