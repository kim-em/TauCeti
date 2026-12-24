/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The central part of the curvature for a compact structure group

Let $`P \to B` be a smooth principal $`K`-bundle whose structure group $`K` is a compact Lie group,
possibly disconnected, with Lie algebra
$`\mathfrak{k} = \mathfrak{z} \oplus [\mathfrak{k}, \mathfrak{k}]`, and let $`p_{\mathfrak{z}}` be
the projection onto the centre $`\mathfrak{z}` along the derived algebra
({name}`TauCeti.Lie.centerProjection`). It commutes with the adjoint action of every element of $`K`
({name}`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`), so it maps tensorial forms of
type {name}`TauCeti.Lie.Ad`, the forms $`\Omega^k(B; \operatorname{ad} P)` on the base with values
in the adjoint bundle, to tensorial forms ({forward}`TauCeti.PrincipalBundle.adCenterProjection`).
Its image consists of the tensorial forms with central values
({forward}`TauCeti.PrincipalBundle.adCenterProjection_eq_self_iff`): these are the forms
$`\Omega^k(B; \mathfrak{z}_P)` on the base with values in the associated bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`. The adjoint action on $`\mathfrak{z}`
factors through the component group $`K / K^0`
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Center")}`TauCeti.Lie.componentGroupCenterRepresentation`),
and may be nontrivial: in $`O(2)` a reflection acts on $`\mathfrak{z} = \mathfrak{so}(2)` by $`-1`.
So $`\mathfrak{z}_P` is a flat bundle that need not be trivial, and the results of
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central`, which concern
{name}`TauCeti.Lie.Ad`-invariant maps, do not apply to $`p_{\mathfrak{z}}`.

Under a bilinear form $`\kappa` on $`\mathfrak{k}` invariant under the adjoint action, the centre is
orthogonal to the derived algebra
({name}`LinearMap.BilinForm.center_le_orthogonal_derivedSeries_one`). So the invariant pairing
$`\kappa(\eta \land \xi)_B` of a tensorial form $`\eta` with a tensorial form $`\xi` with central
values only sees the central part of $`\eta`,
$`\kappa(p_{\mathfrak{z}} \eta \land \xi)_B = \kappa(\eta \land \xi)_B`
({forward}`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`).

This file studies the *central part* $`F^{\mathfrak{z}}_A = p_{\mathfrak{z}} \circ F_A` of the
curvature of a connection form $`A`, a tensorial two-form with central values.

* *The flat connection of $`\mathfrak{z}_P`.* On tensorial forms with central values the covariant
  exterior derivative $`d_A b = db + [A \land b]` is the exterior derivative of the total space
  ({forward}`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`), since central
  values bracket to zero. So it does not depend on the connection
  ({forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCenterProjection_eq`): it is the
  covariant derivative $`d^{\mathfrak{z}}` of the canonical flat connection of $`\mathfrak{z}_P`.
  The projection intertwines the covariant derivatives,
  $`p_{\mathfrak{z}}(d_A b) = d^{\mathfrak{z}}(p_{\mathfrak{z}} b)`
  ({forward}`TauCeti.PrincipalBundle.adCenterProjection_adCovariantExtDeriv`).
* *The central curvature.* As $`p_{\mathfrak{z}}` kills brackets, the bracket term of
  $`F_A = dA + \tfrac{1}{2} [A \land A]` drops out and
  $`F^{\mathfrak{z}}_A = d(p_{\mathfrak{z}} \circ A)` on the total space
  ({forward}`TauCeti.PrincipalBundle.coe_adCenterProjection_adCurvature`); in particular
  $`d^{\mathfrak{z}} F^{\mathfrak{z}}_A = 0`
  ({forward}`TauCeti.PrincipalBundle.mextDerivₗ_coe_adCenterProjection_adCurvature`). The one-form
  $`p_{\mathfrak{z}} \circ A` is not tensorial, since it takes the value $`p_{\mathfrak{z}} \xi` on
  the fundamental vector $`\xi^\sharp`, so this does not make $`F^{\mathfrak{z}}_A` exact in
  $`\Omega^2(B; \mathfrak{z}_P)`.
* *Change of connection.* For a tensorial one-form $`a`,
  $`F^{\mathfrak{z}}_{A + a} = F^{\mathfrak{z}}_A + d^{\mathfrak{z}} a_{\mathfrak{z}}` with
  $`a_{\mathfrak{z}} = p_{\mathfrak{z}} \circ a`
  ({forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_add`), and for two connection
  forms $`F^{\mathfrak{z}}_A = F^{\mathfrak{z}}_{A'} + d^{\mathfrak{z}} (A - A')_{\mathfrak{z}}`
  ({forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_eq_add`). These are the
  identities that make the class of $`F^{\mathfrak{z}}_A` in the twisted de Rham cohomology
  $`H^2(B; \mathfrak{z}_P)` depend only on the bundle; that cohomology and the class are constructed
  in {module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology`.
* *Gauge transformations.* A gauge transformation $`u` transforms the central curvature by pullback,
  $`F^{\mathfrak{z}}_{\Phi_u^* A} = \Phi_u^* F^{\mathfrak{z}}_A`
  ({forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap`); pointwise,
  it acts by $`\operatorname{Ad}(u^{-1})`, which on central values only depends on the connected
  component of $`u`
  ({forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap_apply`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adCenterProjection`: the central part
  $`\eta \mapsto p_{\mathfrak{z}} \circ \eta` of tensorial forms.

## Main results

* {forward}`TauCeti.PrincipalBundle.adCenterProjection_eq_self_iff`: the central part of $`\eta` is
  $`\eta` exactly when $`\eta` has central values.
* {forward}`TauCeti.PrincipalBundle.adCenterProjection_eq_zero_iff`: the central part of $`\eta`
  vanishes exactly when $`\eta` has values in the derived algebra.
* {forward}`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`:
  $`\kappa(p_{\mathfrak{z}} \eta \land \xi)_B = \kappa(\eta \land \xi)_B` when $`\xi` has central
  values.
* {forward}`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`:
  $`d^{\mathfrak{z}} = d` on central tensorial one-forms, for every connection.
* {forward}`TauCeti.PrincipalBundle.adCenterProjection_adCovariantExtDeriv`:
  $`p_{\mathfrak{z}} \circ d_A = d^{\mathfrak{z}} \circ p_{\mathfrak{z}}`.
* {forward}`TauCeti.PrincipalBundle.adCenterProjection_adCovariantDeriv`:
  $`p_{\mathfrak{z}} \circ d_A = d_A \circ p_{\mathfrak{z}}` on sections of the adjoint bundle.
* {forward}`TauCeti.PrincipalBundle.coe_adCenterProjection_adCurvature`:
  $`F^{\mathfrak{z}}_A = d(p_{\mathfrak{z}} \circ A)`.
* {forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_add`:
  $`F^{\mathfrak{z}}_{A + a} = F^{\mathfrak{z}}_A + d^{\mathfrak{z}} a_{\mathfrak{z}}`.
* {forward}`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap`:
  $`F^{\mathfrak{z}}_{\Phi_u^* A} = \Phi_u^* F^{\mathfrak{z}}_A`.

## References

* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke Math. J. 80
  (1995), 737–756, §1 (the central part of the curvature and its constant value on central
  Yang–Mills connections).
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms and the covariant exterior derivative).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {k : ℕ}

variable (G P IB IG k) in
/-- The *central part* $`\eta \mapsto p_{\mathfrak{z}} \circ \eta` of tensorial forms of type
{name}`TauCeti.Lie.Ad`, for a compact structure group: the projection of the values onto the centre
$`\mathfrak{z}` of the Lie algebra along the derived algebra ({name}`TauCeti.Lie.centerProjection`).
Its image consists of the tensorial forms with central values, the forms on the base with values in
the flat bundle $`P \times_{\operatorname{Ad}} \mathfrak{z}`. -/
def adCenterProjection : adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG k :=
  (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G)).restrict fun _ hη ↦
    mem_adTensorialForms.2
      ((mem_adTensorialForms.1 hη).mapCoeff Lie.centerProjection_adjointContinuousLinearMap)

@[simp]
theorem coe_adCenterProjection (η : adTensorialForms G P IB IG k) :
    (adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) η :=
  (rfl)

/-- The central part of a tensorial form, pointwise: its value at {lean}`v` is $`p_{\mathfrak{z}}`
of the value of the form at {lean}`v`. -/
theorem adCenterProjection_val_apply (η : adTensorialForms G P IB IG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    (adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) _ EG k).val x v =
      Lie.centerProjection IG G ((η : SmoothForm (IB.prod IG) _ EG k).val x v) := by
  rw [coe_adCenterProjection,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G)]
  -- `exact` rather than `rw`: the two sides apply `p_𝔷` through the instances of `EG` and of
  -- its synonym `GroupLieAlgebra IG G` respectively, which agree only up to instance unfolding.
  exact RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.centerProjection IG G) _ x v

/-- The central part of a tensorial form takes central values. -/
theorem adCenterProjection_val_apply_mem_center (η : adTensorialForms G P IB IG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    ((adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) _ EG k).val x v :
        GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  rw [adCenterProjection_val_apply]
  exact Lie.centerProjection_apply_mem_center _

/-- *Tensorial forms with central values.* The central part of a tensorial form {lean}`η` is
{lean}`η` exactly when all values of {lean}`η` are central. -/
theorem adCenterProjection_eq_self_iff {η : adTensorialForms G P IB IG k} :
    adCenterProjection G P IB IG k η = η ↔
      ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
        ((η : SmoothForm (IB.prod IG) _ EG k).val x v : GroupLieAlgebra IG G) ∈
          LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  exact forall₂_congr fun x v ↦ Lie.centerProjection_apply_eq_self_iff

/-- *The kernel of the central part.* The central part of a tensorial form {lean}`η` vanishes
exactly when all values of {lean}`η` lie in the derived algebra. -/
theorem adCenterProjection_eq_zero_iff {η : adTensorialForms G P IB IG k} :
    adCenterProjection G P IB IG k η = 0 ↔
      ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
        ((η : SmoothForm (IB.prod IG) _ EG k).val x v : GroupLieAlgebra IG G) ∈
          LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G) 1 := by
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  exact forall₂_congr fun x v ↦ Lie.centerProjection_apply_eq_zero_iff

/-- The central part is idempotent. -/
@[simp]
theorem adCenterProjection_adCenterProjection (η : adTensorialForms G P IB IG k) :
    adCenterProjection G P IB IG k (adCenterProjection G P IB IG k η) =
      adCenterProjection G P IB IG k η :=
  adCenterProjection_eq_self_iff.2 (adCenterProjection_val_apply_mem_center η)

variable [PrincipalBundle G P]

/-- The central part commutes with the pullback by gauge transformations. -/
theorem adCenterProjection_gaugePullback (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG k) :
    adCenterProjection G P IB IG k (gaugePullback u η) =
      gaugePullback u (adCenterProjection G P IB IG k η) :=
  Subtype.ext <| by
    rw [coe_adCenterProjection, coe_gaugePullback, coe_gaugePullback, coe_adCenterProjection]
    exact (SmoothForm.mpullback_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) _ _ _).symm

section Pairing

variable [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}

/-- *An invariant pairing with a central form only sees the central part*: if {lean}`ξ` has central
values, then $`\kappa(p_{\mathfrak{z}} \eta \land \xi)_B = \kappa(\eta \land \xi)_B` for every
tensorial form {lean}`η`. -/
theorem adPairing_adCenterProjection_left (η : adTensorialForms G P IB IG k) {l : ℕ}
    {ξ : adTensorialForms G P IB IG l} (hξ : adCenterProjection G P IB IG l ξ = ξ) :
    adPairing κ hκ (adCenterProjection G P IB IG k η) ξ = adPairing κ hκ η ξ := by
  -- `κ (p_𝔷 X) (p_𝔷 Y) = κ X (p_𝔷 Y)`, as `p_𝔷 Y` is central.
  have hp (X Y : GroupLieAlgebra IG G) :
      κ (Lie.centerProjection IG G X) (Lie.centerProjection IG G Y) =
        κ X (Lie.centerProjection IG G Y) := by
    have h := LieAlgebra.apply_centerProjection_left_of_mem_center
      (Lie.isCompl_center_derivedSeries_one_groupLieAlgebra IG G)
      (Lie.lieInvariant_of_adjoint_invariant (b := κ) hκ) X
      (Lie.centerProjection_apply_mem_center Y)
    rw [← Lie.centerProjection_apply] at h
    -- `exact` rather than `rw [ContinuousLinearMap.toBilinForm_apply]`: `h` reads `κ` as a form on
    -- `GroupLieAlgebra IG G` and the goal as a form on `EG`, which agree only up to unfolding.
    exact h
  refine eq_adPairing_iff.2 ?_
  rw [mpullback_proj_adPairing, ← hξ, coe_adCenterProjection, coe_adCenterProjection]
  -- The type arguments are explicit, as `Lie.centerProjection` is typed on `GroupLieAlgebra IG G`.
  refine (SmoothForm.mapCoeff_wedgeWith_mapCoeff (G₁ := EG) (G₂ := EG) κ
    (Lie.centerProjection IG G) (Lie.centerProjection IG G) _ _).trans (.trans ?_
      (SmoothForm.wedgeWith_mapCoeff_right (G₂ := EG) κ (Lie.centerProjection IG G) _ _).symm)
  refine congrArg (fun μ : EG →L[ℝ] EG →L[ℝ] ℝ ↦ SmoothForm.wedgeWith μ
    (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l)) ?_
  ext X Y
  exact hp X Y

end Pairing

section Connection

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include hβ in
/-- The projection onto the centre kills the bracket {lean}`β`. -/
private theorem centerProjection_bracket (a b : EG) : Lie.centerProjection IG G (β a b) = 0 :=
  (congrArg _ (hβ a b)).trans (Lie.centerProjection_lie a b)

variable [IB.Boundaryless] [IG.Boundaryless]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *The flat connection of $`\mathfrak{z}_P`.* On a tensorial one-form with central values, the
covariant exterior derivative of any connection form is the exterior derivative on the total space,
$`d_A (p_{\mathfrak{z}} \circ b) = d(p_{\mathfrak{z}} \circ b)`: central values bracket to zero with
{lean}`A`. -/
theorem coe_adCovariantExtDeriv_adCenterProjection (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    (adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      mextDerivₗ (IB.prod IG) 1
        (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) b) := by
  rw [coe_adCovariantExtDeriv, coe_adCenterProjection]
  refine gaugeCovariantExtDeriv_eq_mextDerivₗ β A fun x v a ↦ ?_
  rw [← coe_adCenterProjection, adCenterProjection_val_apply]
  exact (hβ _ _).trans (Lie.lie_centerProjection a _)

/-- *The covariant derivative of central forms does not depend on the connection*: it is the
covariant derivative $`d^{\mathfrak{z}}` of the flat bundle
$`P \times_{\operatorname{Ad}} \mathfrak{z}`. -/
theorem adCovariantExtDeriv_adCenterProjection_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (b : adTensorialForms G P IB IG 1) :
    adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) =
      adCovariantExtDeriv hβ hA' (adCenterProjection G P IB IG 1 b) :=
  Subtype.ext <| by
    rw [coe_adCovariantExtDeriv_adCenterProjection, coe_adCovariantExtDeriv_adCenterProjection]

/-- *The central part intertwines the covariant derivatives*:
$`p_{\mathfrak{z}}(d_A b) = d^{\mathfrak{z}}(p_{\mathfrak{z}} b)` for a tensorial one-form
{lean}`b`, since $`p_{\mathfrak{z}}` kills the bracket term $`[A \land b]`. -/
theorem adCenterProjection_adCovariantExtDeriv (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    adCenterProjection G P IB IG 2 (adCovariantExtDeriv hβ hA b) =
      adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) :=
  Subtype.ext <| by
    rw [coe_adCovariantExtDeriv_adCenterProjection, coe_adCenterProjection,
      coe_adCovariantExtDeriv]
    exact mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ (F := EG) β _
      (centerProjection_bracket hβ) A b

omit [IB.Boundaryless] in
/-- *The central part intertwines the covariant derivatives of sections*:
$`p_{\mathfrak{z}}(d_A \xi) = d_A(p_{\mathfrak{z}} \xi)` for a section {lean}`ξ` of the adjoint
bundle. Both sides are $`d(p_{\mathfrak{z}} \xi)`: $`p_{\mathfrak{z}}` kills the bracket term
$`[A, \xi]`, and the central values of $`p_{\mathfrak{z}} \xi` bracket to zero with {lean}`A`. -/
theorem adCenterProjection_adCovariantDeriv (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    adCenterProjection G P IB IG 1 (adCovariantDeriv hβ hA ξ) =
      adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) :=
  Subtype.ext <| Subtype.ext <| by
  rw [coe_adCovariantDeriv, coe_adCenterProjection, coe_adCovariantDeriv,
    mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ (F := EG) β _ (centerProjection_bracket hβ),
    mextDerivₗ_apply, ← coe_adCenterProjection]
  -- The central values of `p_𝔷 ξ` bracket to zero with `A`.
  refine (gaugeCovariantDeriv_val_eq_mextDeriv β A fun x a ↦ ?_).symm
  rw [adCenterProjection_val_apply]
  exact (hβ _ _).trans (Lie.lie_centerProjection a _)

/-- *The central curvature on the total space.* The central part of the curvature is the exterior
derivative of the central part of the connection form,
$`F^{\mathfrak{z}}_A = d(p_{\mathfrak{z}} \circ A)`: the projection kills the bracket term of
$`F_A = dA + \tfrac{1}{2} [A \land A]`. The one-form $`p_{\mathfrak{z}} \circ A` is not tensorial,
so this does not make $`F^{\mathfrak{z}}_A` exact as a form on the base. -/
theorem coe_adCenterProjection_adCurvature (hA : IsConnectionForm A) :
    (adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      mextDerivₗ (IB.prod IG) 1
        (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) A) := by
  rw [coe_adCenterProjection, coe_adCurvature]
  exact mapCoeff_gaugeCurvature_eq_mextDerivₗ (F := EG) β _ (centerProjection_bracket hβ) A

/-- *The Bianchi identity for the central curvature*: the exterior derivative of
$`F^{\mathfrak{z}}_A` on the total space vanishes, $`d^{\mathfrak{z}} F^{\mathfrak{z}}_A = 0`. -/
theorem mextDerivₗ_coe_adCenterProjection_adCurvature (hA : IsConnectionForm A) :
    mextDerivₗ (IB.prod IG) 2
        (adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) = 0 := by
  rw [coe_adCenterProjection_adCurvature]
  exact LinearMap.congr_fun
    (mextDerivₗ_comp_mextDerivₗ (I := IB.prod IG) (M := ManifoldTotalSpace G P) (F := EG) 1) _

/-- *Change of connection for the central curvature*: for a connection form {lean}`A` and a
tensorial one-form {lean}`a`,
$`F^{\mathfrak{z}}_{A + a} = F^{\mathfrak{z}}_A + d^{\mathfrak{z}} a_{\mathfrak{z}}` with
$`a_{\mathfrak{z}} = p_{\mathfrak{z}} \circ a`: the central curvatures of two connections differ by
the covariant derivative of a central tensorial one-form. -/
theorem adCenterProjection_adCurvature_add (hA : IsConnectionForm A)
    (a : adTensorialForms G P IB IG 1) :
    adCenterProjection G P IB IG 2
        (adCurvature hβ (hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property))) =
      adCenterProjection G P IB IG 2 (adCurvature hβ hA) +
        adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 a) :=
  Subtype.ext <| by
    rw [Submodule.coe_add, coe_adCovariantExtDeriv_adCenterProjection,
      coe_adCenterProjection_adCurvature, coe_adCenterProjection_adCurvature, map_add, map_add]

/-- *The central curvatures of two connections* differ by the covariant derivative of the central
part of their difference:
$`F^{\mathfrak{z}}_A = F^{\mathfrak{z}}_{A'} + d^{\mathfrak{z}} (A - A')_{\mathfrak{z}}`. -/
theorem adCenterProjection_adCurvature_eq_add (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) =
      adCenterProjection G P IB IG 2 (adCurvature hβ hA') +
        adCovariantExtDeriv hβ hA'
          (adCenterProjection G P IB IG 1
            ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩) :=
  Subtype.ext <| by
    rw [Submodule.coe_add, coe_adCovariantExtDeriv_adCenterProjection,
      coe_adCenterProjection_adCurvature, coe_adCenterProjection_adCurvature, ← map_add, ← map_add,
      add_sub_cancel]

/-- *The central curvature under gauge transformations*:
$`F^{\mathfrak{z}}_{\Phi_u^* A} = \Phi_u^* F^{\mathfrak{z}}_A`. -/
theorem adCenterProjection_adCurvature_mpullback_gaugeMap (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    adCenterProjection G P IB IG 2 (adCurvature hβ (hA.mpullback_gaugeMap u.property)) =
      gaugePullback u (adCenterProjection G P IB IG 2 (adCurvature hβ hA)) := by
  rw [adCurvature_mpullback_gaugeMap, adCenterProjection_gaugePullback]

/-- *The central curvature under gauge transformations, pointwise*: at each point {lean}`x` of the
total space, a gauge transformation {lean}`u` acts on the central curvature by
$`\operatorname{Ad}(u(x)^{-1})`, which on central values only depends on the connected component of
$`u(x)` in the structure group. -/
theorem adCenterProjection_adCurvature_mpullback_gaugeMap_apply (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (adCenterProjection G P IB IG 2 (adCurvature hβ (hA.mpullback_gaugeMap u.property)) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) ((u : ManifoldTotalSpace G P → G) x)⁻¹
        ((adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x ![v, w]) := by
  simp only [adCenterProjection_val_apply, coe_adCurvature,
    IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply hβ hA
      (contMDiff_of_mem_gaugeGroup u.property)]
  exact Lie.centerProjection_adjointContinuousLinearMap _ _

end Connection

end TauCeti.PrincipalBundle
