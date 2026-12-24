/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atiyah–Bott form and the curvature moment map of a principal bundle

Let $`P \to \Sigma` be a smooth principal $`G`-bundle over a closed oriented surface, with Lie
algebra $`\mathfrak{g}`, and let $`\kappa` be a bilinear form on $`\mathfrak{g}` invariant under the
adjoint action, such as an {name}`TauCeti.Lie.Ad`-invariant inner product of a compact group. The
connection forms on $`P` form an affine space over the tensorial one-forms of type
{name}`TauCeti.Lie.Ad`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.isConnectionForm_iff_isAdTensorialForm_sub`), the
one-forms on $`\Sigma` with values in the adjoint bundle $`\operatorname{ad}(P)`. So the tangent
space of the space of connections at every point is the vector space of tensorial one-forms
({name}`TauCeti.PrincipalBundle.adTensorialForms` in degree $`1`), and the Lie algebra of the gauge
group is the space of tensorial zero-forms, the equivariant maps $`\xi : P \to \mathfrak{g}`,
$`\xi(x \cdot g) = \operatorname{Ad}(g^{-1}) \xi(x)`. This file defines, for a principal bundle that
need not be trivial:

* *The Atiyah–Bott form* $`\Omega(a, b) = \int_{\Sigma} \kappa(a \land b)`
  ({forward}`TauCeti.PrincipalBundle.atiyahBottForm`), where $`\kappa(a \land b)` is the real
  two-form on $`\Sigma` whose pullback to $`P` is the paired wedge of $`a` and $`b`
  ({name}`TauCeti.PrincipalBundle.adPairing`). It is the same bilinear form on the tangent space at
  every connection. For a symmetric $`\kappa` it is alternating
  ({forward}`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`), and for a symmetric nondegenerate
  $`\kappa` it is weakly nondegenerate
  ({forward}`TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`), by the nondegeneracy of the
  integrated pairing of tensorial forms
  ({name}`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`). For a connection form
  $`A_0`, the one-form $`\theta_A(b) = \frac{1}{2} \Omega(A - A_0, b)` on the affine space of
  connection forms ({forward}`TauCeti.PrincipalBundle.atiyahBottPrimitive`) changes along the line
  $`A + t a` with derivative $`\frac{1}{2} \Omega(a, b)`. So for a symmetric $`\kappa` its
  directional derivatives along constant directions satisfy
  $`\partial_a \theta(b) - \partial_b \theta(a) = \Omega(a, b)` at every connection form
  ({forward}`TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`). This identity
  is the formula $`\Omega = d\theta` evaluated on constant vector fields, the informal content of
  $`\Omega` being exact and hence closed; no exterior derivative on the affine space of connections
  is formalised here, so only this identity is stated.
* *The curvature moment map* $`\langle\mu(A), \xi\rangle = \int_{\Sigma} \kappa(F_A, \xi)`
  ({forward}`TauCeti.PrincipalBundle.atiyahBottMoment`), for a connection form $`A` with curvature
  $`F_A`, a tensorial two-form
  ({name}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`). It vanishes
  at flat connections
  ({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero`), and for a
  nondegenerate $`\kappa` only there
  ({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_iff`): if $`F_A \ne 0`, some section
  $`\xi` of $`\operatorname{ad}(P)` has $`\int_{\Sigma} \kappa(F_A, \xi) \ne 0`, by the same
  nondegeneracy.

Both are invariant under the gauge group. A gauge function $`u` acts on connection forms and on
tensorial forms by pullback along its automorphism $`\Phi_u : x \mapsto x \cdot u(x)`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`,
{name}`TauCeti.PrincipalBundle.gaugePullback`), a right action. The Atiyah–Bott form is preserved,
$`\Omega(\Phi_u^* a, \Phi_u^* b) = \Omega(a, b)`
({forward}`TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`), so the gauge group acts on the
affine space of connections preserving $`\Omega`, with linear part the action on tensorial
one-forms. The moment map is equivariant,
$`\langle\mu(\Phi_u^* A), \Phi_u^* \xi\rangle = \langle\mu(A), \xi\rangle`
({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`): the curvature of $`\Phi_u^* A`
is $`\Phi_u^* F_A`, and the pairing $`\kappa(F_A, \xi)` on the base is gauge invariant
({name}`TauCeti.PrincipalBundle.adPairing_gaugePullback`). Read with the left action
$`u \cdot A = \Phi_{u^{-1}}^* A`, this is the coadjoint equivariance
$`\mu(u \cdot A) = \operatorname{Ad}^*_u \mu(A)` of the gauge group acting on its Lie algebra by
$`u \cdot \xi = \Phi_{u^{-1}}^* \xi`.

*The moment map equation.* The infinitesimal generator of $`\xi` at $`A` is $`\xi_A = -d_A \xi`, a
tensorial one-form ({name}`TauCeti.PrincipalBundle.adCovariantDeriv`): along the gauge
transformations $`\exp(t \xi)` acting on the left, $`A` moves with velocity $`-d_A \xi` at $`t = 0`
({name}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`). Along a
line of connections, $`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]`
({name}`TauCeti.PrincipalBundle.adCurvature_add_smul`), and the covariant Leibniz rule on the total
space
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Leibniz")}`TauCeti.wedgeWith_gaugeCovariantExtDeriv`)
descends to $`\kappa(d_A b, \xi) = d \kappa(b, \xi) + \kappa(\xi_A \land b)` on $`\Sigma`
({name}`TauCeti.PrincipalBundle.adPairing_adCovariantExtDeriv`), whose exact term integrates to zero
by Stokes' theorem on the closed surface. Hence
$`\langle\mu(A + t b), \xi\rangle = \langle\mu(A), \xi\rangle + t \Omega(\xi_A, b) + (t^2 / 2) \int_{\Sigma} \kappa([b \land b], \xi)`
({forward}`TauCeti.PrincipalBundle.atiyahBottMoment_add_smul`), and the derivative at $`t = 0` is
the moment map equation $`\iota_{\xi_A} \Omega = d\mu_\xi` in directional form
({forward}`TauCeti.PrincipalBundle.hasDerivAt_atiyahBottMoment_add_smul`). Besides the invariance of
$`\kappa` under the adjoint action, this uses its symmetry and the infinitesimal invariance
$`\kappa([u, v], w) = \kappa(u, [v, w])` that it implies
({name (scope := "TauCeti.Geometry.Lie.Adjoint.InvariantForm")}`TauCeti.Lie.apply_lie_apply_of_adjoint_invariant`).

The same constructions for the trivial bundle, written directly with $`\mathfrak{g}`-valued forms on
$`\Sigma`, are
{name (scope := "TauCeti.Geometry.Symplectic.AtiyahBott.TrivialBundle")}`TauCeti.atiyahBottFormWith`
and
{name (scope := "TauCeti.Geometry.Symplectic.AtiyahBott.TrivialBundle")}`TauCeti.atiyahBottMomentWith`
of {module -checked}`TauCeti.Geometry.Symplectic.AtiyahBott.TrivialBundle`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.atiyahBottForm` applied to hκ and o: the Atiyah–Bott form on the
  tensorial one-forms.
* {forward}`TauCeti.PrincipalBundle.atiyahBottPrimitive` applied to hκ, o, hA₀ and hA: the primitive
  $`b \mapsto \frac{1}{2} \Omega(A - A_0, b)` of the Atiyah–Bott form at a connection form $`A`,
  based at $`A_0`.
* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment` applied to hκ, o, hβ and hA: the curvature
  pairing $`\xi \mapsto \int_{\Sigma} \kappa(F_A, \xi)` of a connection form $`A`.

## Main results

* {forward}`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`: the Atiyah–Bott form of a symmetric
  $`\kappa` is alternating.
* {forward}`TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`: for a symmetric nondegenerate
  $`\kappa` it is weakly nondegenerate.
* {forward}`TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`: for a symmetric
  $`\kappa`, $`\Omega(a, b) = \partial_a \theta(b) - \partial_b \theta(a)` for the primitive
  $`\theta`, along constant directions.
* {forward}`TauCeti.PrincipalBundle.atiyahBottForm_gaugePullback`: gauge transformations preserve
  it.
* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment_gaugePullback`: the curvature moment map is
  gauge equivariant.
* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment_eq_zero_iff`: for a nondegenerate $`\kappa` its
  zero level is the flat connections.
* {forward}`TauCeti.PrincipalBundle.atiyahBottMoment_add_smul`,
  {forward}`TauCeti.PrincipalBundle.hasDerivAt_atiyahBottMoment_add_smul`: the moment map along a
  line of connections, and the moment map equation $`\iota_{\xi_A} \Omega = d\mu_\xi`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the curvature as an equivariant moment map for the
  gauge group acting on the connections of a principal bundle).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§25.3–25.4.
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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))

/-! ### The Atiyah–Bott form -/

/-- The *Atiyah–Bott form* $`\Omega(a, b) = \int_{\Sigma} \kappa(a \land b)` on the tangent space of
the space of connections of a principal bundle over a closed oriented surface $`\Sigma`: the
tensorial one-forms of type {name}`TauCeti.Lie.Ad`, paired by an {name}`TauCeti.Lie.Ad`-invariant
bilinear form {lean}`κ` on the Lie algebra. It does not depend on the base connection. For a
symmetric {lean}`κ` it is alternating ({forward}`TauCeti.PrincipalBundle.atiyahBottForm_isAlt`), and
for a symmetric nondegenerate {lean}`κ` weakly nondegenerate
({forward}`TauCeti.PrincipalBundle.atiyahBottForm_nondegenerate`). -/
def atiyahBottForm : LinearMap.BilinForm ℝ (adTensorialForms G P IB IG 1) :=
  (adPairing κ hκ).compr₂ (SmoothForm.integralTopFormₗ o)

theorem atiyahBottForm_apply (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o a b = integralTopForm o (adPairing κ hκ a b).val := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, SmoothForm.integralTopFormₗ_apply]

/-- The Atiyah–Bott form of a symmetric {lean}`κ` is antisymmetric. -/
theorem atiyahBottForm_swap (hκs : ∀ u v, κ u v = κ v u) (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o b a = -atiyahBottForm hκ o a b := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, LinearMap.compr₂_apply, adPairing_swap hκs a b,
    map_neg]

/-- The Atiyah–Bott form of a symmetric {lean}`κ` is alternating. -/
theorem atiyahBottForm_isAlt (hκs : ∀ u v, κ u v = κ v u) :
    (atiyahBottForm (P := P) hκ o).IsAlt :=
  fun a ↦ by
    have h := atiyahBottForm_swap (P := P) hκ o hκs a a
    linarith

/-- *Gauge transformations preserve the Atiyah–Bott form*:
$`\Omega(\Phi_u^* a, \Phi_u^* b) = \Omega(a, b)`. -/
@[simp]
theorem atiyahBottForm_gaugePullback (u : gaugeGroup G P IB IG)
    (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o (gaugePullback u a) (gaugePullback u b) = atiyahBottForm hκ o a b := by
  rw [atiyahBottForm, LinearMap.compr₂_apply, LinearMap.compr₂_apply, adPairing_gaugePullback]

/-- *The Atiyah–Bott form is weakly nondegenerate* when {lean}`κ` is symmetric and nondegenerate: if
$`\Omega(a, b) = 0` for every tensorial one-form $`b`, then $`a = 0`, and likewise in the second
argument. -/
theorem atiyahBottForm_nondegenerate [T2Space B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) : (atiyahBottForm (P := P) hκ o).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (atiyahBottForm (P := P) hκ o) := fun a ha ↦ by
    by_contra hne
    obtain ⟨b, hb⟩ := exists_integralTopForm_adPairing_ne_zero o (show 1 + 1 = 2 from rfl) hκ' hne
    have h := ha b
    rw [atiyahBottForm_apply] at h
    exact hb (by rwa [LinearEquiv.cast_refl_apply])
  refine ⟨hleft, fun b hb ↦ hleft b fun a ↦ ?_⟩
  rw [atiyahBottForm_swap hκ o hκs, hb, neg_zero]

/-! ### A primitive of the Atiyah–Bott form -/

section Primitive

variable {A₀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The *primitive of the Atiyah–Bott form* based at a connection form {lean}`A₀`: the one-form
$`\theta_A(b) = \frac{1}{2} \Omega(A - A_0, b)` on the affine space of connection forms. For a
symmetric {lean}`κ` its directional derivatives satisfy
$`\partial_a \theta(b) - \partial_b \theta(a) = \Omega(a, b)`
({forward}`TauCeti.PrincipalBundle.deriv_atiyahBottPrimitive_add_smul_sub_deriv`). -/
def atiyahBottPrimitive (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 1 →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • atiyahBottForm hκ o ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩

theorem atiyahBottPrimitive_apply (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    atiyahBottPrimitive hκ o hA₀ hA b = (2 : ℝ)⁻¹ *
      atiyahBottForm hκ o ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩ b :=
  (rfl)

/-- *The primitive along a line of connections*:
$`\theta_{A + t a}(b) = \theta_A(b) + (t / 2) \Omega(a, b)`. -/
theorem atiyahBottPrimitive_add_smul (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A)
    (a b : adTensorialForms G P IB IG 1) (t : ℝ) :
    atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b =
      atiyahBottPrimitive hκ o hA₀ hA b + t / 2 * atiyahBottForm hκ o a b := by
  have h : (⟨A + t • (a : SmoothForm _ _ EG 1) - A₀, mem_adTensorialForms.2
      ((hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)).isAdTensorialForm_sub
        hA₀)⟩ : adTensorialForms G P IB IG 1) =
      ⟨A - A₀, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA₀)⟩ + t • a :=
    Subtype.ext (by rw [Submodule.coe_add, Submodule.coe_smul]; exact add_sub_right_comm _ _ _)
  rw [atiyahBottPrimitive_apply, atiyahBottPrimitive_apply, h, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Along the line $`A + t a`, the primitive $`\theta_{A + t a}(b)` has derivative
$`\frac{1}{2} \Omega(a, b)`. -/
theorem hasDerivAt_atiyahBottPrimitive_add_smul (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) (a b : adTensorialForms G P IB IG 1) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b)
      ((2 : ℝ)⁻¹ * atiyahBottForm hκ o a b) t₀ := by
  simp_rw [atiyahBottPrimitive_add_smul hκ o hA₀ hA a b]
  convert ((hasDerivAt_id t₀).mul_const ((2 : ℝ)⁻¹ * atiyahBottForm hκ o a b)).const_add
    (atiyahBottPrimitive hκ o hA₀ hA b) using 1
  · funext t
    simp only [id]
    ring
  · ring

/-- *The Atiyah–Bott form as a derivative of its primitive*: for a symmetric {lean}`κ` and the
primitive $`\theta` based at any connection form,
$`\partial_a \theta(b) - \partial_b \theta(a) = \Omega(a, b)` at every connection form {lean}`A`,
where $`\partial_a` is the derivative at $`t = 0` along the line $`A + t a`. This is the formula
$`\Omega = d\theta` evaluated on the constant vector fields {lean}`a` and {lean}`b`; no exterior
derivative on the affine space of connections is formalised here. -/
theorem deriv_atiyahBottPrimitive_add_smul_sub_deriv (hκs : ∀ u v, κ u v = κ v u)
    (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A) (a b : adTensorialForms G P IB IG 1) :
    deriv (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 a.property).smul t)) b) 0 -
      deriv (fun t : ℝ ↦ atiyahBottPrimitive hκ o hA₀
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) a) 0 =
      atiyahBottForm hκ o a b := by
  rw [(hasDerivAt_atiyahBottPrimitive_add_smul hκ o hA₀ hA a b 0).deriv,
    (hasDerivAt_atiyahBottPrimitive_add_smul hκ o hA₀ hA b a 0).deriv,
    atiyahBottForm_swap hκ o hκs b a]
  ring

end Primitive

/-! ### The curvature moment map -/

variable [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The *curvature moment map* of the gauge action on the connections of a principal bundle over a
closed oriented surface: the pairing $`\langle\mu(A), \xi\rangle = \int_{\Sigma} \kappa(F_A, \xi)`
of the curvature $`F_A` of a connection form {lean}`A` with an element $`\xi` of the Lie algebra of
the gauge group, a tensorial zero-form. Here {lean}`β` is the bracket of the Lie algebra. -/
def atiyahBottMoment (hA : IsConnectionForm A) : adTensorialForms G P IB IG 0 →ₗ[ℝ] ℝ :=
  (SmoothForm.integralTopFormₗ o).comp (adPairing κ hκ (adCurvature hβ hA))

theorem atiyahBottMoment_apply (hA : IsConnectionForm A) (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ =
      integralTopForm o (adPairing κ hκ (adCurvature hβ hA) ξ).val := by
  rw [atiyahBottMoment, LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply]

/-- *The curvature moment map is gauge equivariant*:
$`\langle\mu(\Phi_u^* A), \Phi_u^* \xi\rangle = \langle\mu(A), \xi\rangle`. The curvature of
$`\Phi_u^* A` is $`\Phi_u^* F_A`, and the pairing on the base is gauge invariant. -/
theorem atiyahBottMoment_gaugePullback (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) =
      atiyahBottMoment hκ o hβ hA ξ := by
  rw [atiyahBottMoment, atiyahBottMoment, LinearMap.comp_apply, LinearMap.comp_apply,
    adCurvature_mpullback_gaugeMap, adPairing_gaugePullback]

/-- *The curvature moment map vanishes at flat connections.* -/
theorem atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) : atiyahBottMoment hκ o hβ hA = 0 := by
  have h0 : adCurvature hβ hA = 0 := Subtype.ext (by rw [coe_adCurvature, hF, Submodule.coe_zero])
  rw [atiyahBottMoment, h0, map_zero, LinearMap.comp_zero]

/-! ### The moment map equation -/

section MomentMapEquation

variable [T2Space B]

/-- *The moment map along a line of connections.* For a symmetric {lean}`κ` invariant under the
adjoint action,
$`\langle\mu(A + t b), \xi\rangle = \langle\mu(A), \xi\rangle + t \Omega(\xi_A, b) + (t^2 / 2) \int_{\Sigma} \kappa([b \land b], \xi)`,
where $`\xi_A = -d_A \xi` is the infinitesimal generator of the gauge action. -/
theorem atiyahBottMoment_add_smul (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (t : ℝ) (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t))
        ξ =
      atiyahBottMoment hκ o hβ hA ξ + t * atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b +
        t ^ 2 / 2 * SmoothForm.integralTopFormₗ o (adPairing κ hκ (adBracket hβ b b) ξ) := by
  rw [atiyahBottMoment, atiyahBottMoment, atiyahBottForm, adCurvature_add_smul hβ hA b t]
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, adPairing_adCovariantExtDeriv hβ hκ hκs hA,
    SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero, smul_eq_mul]
  ring

/-- *The moment map equation* $`\iota_{\xi_A} \Omega = d\mu_\xi`, in directional form: along the
line $`A + t b` through any connection form {lean}`A`, the derivative of $`\langle\mu, \xi\rangle`
at $`t = 0` is $`\Omega(\xi_A, b)`, where $`\xi_A = -d_A \xi` is the infinitesimal generator of the
gauge action.
-/
theorem hasDerivAt_atiyahBottMoment_add_smul (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    HasDerivAt (fun t : ℝ ↦ atiyahBottMoment hκ o hβ
        (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) ξ)
      (atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b) 0 := by
  simp_rw [atiyahBottMoment_add_smul hκ o hβ hκs hA]
  set c₁ := atiyahBottForm hκ o (-adCovariantDeriv hβ hA ξ) b
  set c₂ := SmoothForm.integralTopFormₗ o (adPairing κ hκ (adBracket hβ b b) ξ)
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add
    (atiyahBottMoment hκ o hβ hA ξ)).add (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const c₂)
  convert h using 1
  · funext t
    simp only [Pi.add_apply, id, mul_comm t]
  · simp

end MomentMapEquation

/-! ### The flat connections -/

section Flat

variable [T2Space B]

/-- *The zero level of the curvature moment map is the flat connections*: for a nondegenerate
{lean}`κ`, $`\mu(A) = 0` exactly when the curvature $`F_A` vanishes. -/
theorem atiyahBottMoment_eq_zero_iff (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) : atiyahBottMoment hκ o hβ hA = 0 ↔ gaugeCurvature β A = 0 := by
  refine ⟨fun h ↦ ?_, atiyahBottMoment_eq_zero_of_gaugeCurvature_eq_zero hκ o hβ hA⟩
  by_contra hne
  have hF : adCurvature hβ hA ≠ 0 := fun h0 ↦ hne (by
    have h1 := congrArg Subtype.val h0
    rwa [coe_adCurvature] at h1)
  obtain ⟨ξ, hξ⟩ := exists_integralTopForm_adPairing_ne_zero o (show 2 + 0 = 2 from rfl) hκ' hF
  have hμ := LinearMap.congr_fun h ξ
  rw [atiyahBottMoment_apply, LinearMap.zero_apply] at hμ
  exact hξ (by rwa [LinearEquiv.cast_refl_apply])

end Flat

end TauCeti.PrincipalBundle
