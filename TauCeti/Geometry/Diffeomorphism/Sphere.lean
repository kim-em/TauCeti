/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonal group acts on the sphere by diffeomorphisms

A linear isometry equivalence of a real inner product space $`E` preserves norms, so it restricts to
a self-map of the unit sphere; this file shows that restriction is a diffeomorphism of the sphere as
an analytic manifold, and assembles the restrictions into a group homomorphism from the group of
linear isometry equivalences of $`E` to the group $`\operatorname{Diff}(S)` of $`C^m`
self-diffeomorphisms of the unit sphere $`S` of $`E`, modelled on $`\mathcal{R} n`, into the
self-diffeomorphism group of {module}`TauCeti.Geometry.Diffeomorphism.Group`. Taking
{forward_lean}`E = EuclideanSpace ℝ (Fin (n + 1))`, whose linear isometry group is the orthogonal
group $`O(n + 1)`, this is the reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)`.

The inclusion is continuous for the subspace topology on $`O(n + 1)` and the weak Whitney $`C^m`
topology on the diffeomorphism group, from {module}`TauCeti.Geometry.Diffeomorphism.Topology`. More
generally, restricting a continuous family of linear isometry equivalences to the unit sphere gives
a continuous family of $`C^m` maps. This is the map whose source and target the Smale conjecture
$`\operatorname{Diff}(S^3) \simeq O(4)` (Kir97, Problem 4.34, Hatcher) compares: the conjecture
asserts that {forward_lean}`TauCeti.orthogonalToDiffSphere 3 ω` is a homotopy equivalence, a
statement that needs the continuity proved here.

## Main definitions

* {name}`LinearIsometryEquiv.unitSphereEquiv`: the self-equivalence of the unit sphere
  obtained by restricting a linear isometry equivalence.
* {forward}`LinearIsometryEquiv.unitSphereDiffeomorph`: that restriction as a $`C^m`
  diffeomorphism of the unit sphere, viewed as a manifold modelled on $`\mathcal{R} n`.
* {forward}`LinearIsometryEquiv.unitSphereDiffHom`: the group homomorphism
  $`(E \simeq_{\ell i}[\mathbb{R}] E) \to^{*} \operatorname{Diff}^{m}_{\mathcal{R} n}(S(E))` from
  the linear isometry equivalences of $`E` to the $`C^m` diffeomorphisms of its unit sphere $`S(E)`.
* {forward}`TauCeti.orthogonalToDiffSphere`: the reference inclusion
  $`O(n + 1) \to \operatorname{Diff}(S^n)`, the case
  {forward_lean}`E = EuclideanSpace ℝ (Fin (n + 1))` of
  {forward (full := LinearIsometryEquiv.unitSphereDiffHom)}`unitSphereDiffHom`.

## Main results

* {forward}`LinearIsometryEquiv.contMDiff_unitSphereEquiv`: the restriction to the unit sphere is
  $`C^m` for every smoothness exponent, so the linear isometry group acts on the unit sphere by
  $`C^m` maps (a {name}`ContMDiffConstSMul` instance). So does the group of linear isometries over
  any scalar ring, such as the unitary group of a complex inner product space, since by the
  Mazur–Ulam theorem they are real linear.
* {forward}`LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv`: the differential of the
  restriction, read in the ambient spaces through the sphere inclusions, is the linear isometry
  itself.
* {name}`LinearIsometryEquiv.isometry_unitSphereEquiv`: it is an isometry for the distance the
  sphere inherits from $`E`, so the action is by isometries of the round sphere.
* {forward}`LinearIsometryEquiv.unitSphereDiffeomorph_neg_apply`: the diffeomorphism induced by
  $`-1 \in O(n + 1)` is the antipodal map.
* {name}`TauCeti.LinearMap.eq_of_eqOn_unitSphere`: a linear map is
  determined by its values on the unit sphere, whence
  {forward}`LinearIsometryEquiv.unitSphereDiffHom_injective` and
  {forward}`TauCeti.orthogonalToDiffSphere_injective`: the inclusion is injective, so $`O(n + 1)` is
  realised as a subgroup of $`\operatorname{Diff}(S^n)`.
* {forward}`Continuous.toContMDiffMap_unitSphereDiffeomorph`: the restriction to the unit sphere of
  a continuous family of linear isometry equivalences is continuous in the weak Whitney topology.
* {forward}`TauCeti.continuous_orthogonalToDiffSphere`: the reference inclusion
  $`O(n + 1) \to \operatorname{Diff}(S^n)` is continuous, and
  {forward}`TauCeti.isClosedEmbedding_orthogonalToDiffSphere`: it is a closed embedding.
* {forward}`TauCeti.continuousOrthogonalToDiffSphere`: the reference inclusion packaged as a
  continuous map.

## Implementation notes

The declarations extending {name}`LinearIsometryEquiv` here and in
{module}`TauCeti.Geometry.Sphere.LinearIsometry` live in the root-level {name}`LinearIsometryEquiv`
namespace, allowing receiver notation. The reference inclusion remains project-owned top-level API
as {forward}`TauCeti.orthogonalToDiffSphere`; the
auxiliary linear-map lemma remains in the TauCeti.LinearMap namespace as explained
in the generic file.
-/

public section

open Metric Module
open scoped Manifold ContDiff

namespace LinearIsometryEquiv

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

/-- The restriction of a linear isometry equivalence to the unit sphere is $`C^m`, for every
smoothness exponent {lean}`m`. -/
theorem contMDiff_unitSphereEquiv (e : E ≃ₗᵢ[ℝ] F) :
    ContMDiff (𝓡 n) (𝓡 k) m (unitSphereEquiv e) := by
  have h : ContMDiff (𝓡 n) 𝓘(ℝ, F) m fun x : sphere (0 : E) 1 => e (x : E) :=
    (e.toContinuousLinearEquiv : E →L[ℝ] F).contDiff.comp_contMDiff contMDiff_coe_sphere
  refine (h.codRestrict_sphere (n := k) fun x =>
    (map_mem_unitSphere_iff e _).2 x.property).congr fun x => ?_
  exact Subtype.ext (coe_unitSphereEquiv_apply e x)

/-- The differential of the restriction of a linear isometry to the unit spheres, read in the
ambient space through the inclusion of the target sphere, is the linear isometry applied to the
tangent vector read in the ambient space. -/
-- Compute the ambient derivative before exposing its tangent-space identification.
@[simp↓]
theorem mvfderiv_coe_sphere_unitSphereEquiv (e : E ≃ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 k) ((↑) : sphere (0 : F) 1 → F) (unitSphereEquiv e x)
        (mfderiv (𝓡 n) (𝓡 k) (unitSphereEquiv e) x v) =
      e (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v) := by
  have hcomp : ((↑) : sphere (0 : F) 1 → F) ∘ unitSphereEquiv e =
      e ∘ ((↑) : sphere (0 : E) 1 → E) :=
    funext fun y ↦ coe_unitSphereEquiv_apply e y
  rw [← mvfderiv_comp_apply x (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    ((contMDiff_unitSphereEquiv (m := 1) e).mdifferentiableAt one_ne_zero), hcomp,
    mvfderiv_comp_apply x ((e.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv, e.fderiv]
  simp [mvfderiv]

/-- The diffeomorphism between unit spheres induced by a linear isometry equivalence. -/
def unitSphereDiffeomorph (e : E ≃ₗᵢ[ℝ] F) (m : ℕ∞ω) :
    sphere (0 : E) 1 ≃ₘ^m⟮𝓡 n, 𝓡 k⟯ sphere (0 : F) 1 where
  toEquiv := unitSphereEquiv e
  contMDiff_toFun := contMDiff_unitSphereEquiv e
  contMDiff_invFun := by
    simpa only [unitSphereEquiv_symm] using
      (contMDiff_unitSphereEquiv (n := k) (k := n) e.symm)

@[simp]
theorem coe_unitSphereDiffeomorph_apply (e : E ≃ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    ((unitSphereDiffeomorph (n := n) (k := k) e m x : sphere (0 : F) 1) : F) = e x :=
  coe_unitSphereEquiv_apply e x

/-- The underlying function of {lean}`unitSphereDiffeomorph (n := n) (k := k) e m` is the
restriction of {lean}`e` to the unit spheres. Not a simp lemma:
{name}`coe_unitSphereDiffeomorph_apply` already evaluates the coordinates. -/
theorem coe_unitSphereDiffeomorph (e : E ≃ₗᵢ[ℝ] F) :
    ⇑(unitSphereDiffeomorph (n := n) (k := k) e m) = unitSphereEquiv e :=
  (rfl)

@[simp]
theorem unitSphereDiffeomorph_toEquiv (e : E ≃ₗᵢ[ℝ] F) :
    (unitSphereDiffeomorph (n := n) (k := k) e m).toEquiv = unitSphereEquiv e :=
  (rfl)

@[simp]
theorem unitSphereDiffeomorph_symm (e : E ≃ₗᵢ[ℝ] F) :
    (unitSphereDiffeomorph (n := n) (k := k) e m).symm =
      unitSphereDiffeomorph (n := k) (k := n) e.symm m :=
  _root_.Diffeomorph.ext fun x => Equiv.congr_fun (by
    rw [_root_.Diffeomorph.symm_toEquiv, unitSphereDiffeomorph_toEquiv,
      unitSphereDiffeomorph_toEquiv,
      unitSphereEquiv_symm]) x

/-- The antipodal map of the unit sphere is the diffeomorphism induced by $`-1`, the element of
$`O(n + 1)` given by {name}`LinearIsometryEquiv.neg`. In particular Mathlib's
{name}`contMDiff_neg_sphere` is the case $`e = -1` of {name}`contMDiff_unitSphereEquiv`. -/
theorem unitSphereDiffeomorph_neg_apply (x : sphere (0 : E) 1) :
    unitSphereDiffeomorph (n := n) (k := n) (_root_.LinearIsometryEquiv.neg ℝ) m x = -x := by
  ext
  simp

/-- The inclusion of the linear isometry group of {lean}`E` into the group of self-diffeomorphisms
of its unit sphere. For {forward_lean}`E = EuclideanSpace ℝ (Fin (n + 1))` this is the reference
inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)`; see {forward}`TauCeti.orthogonalToDiffSphere`.
-/
def unitSphereDiffHom (m : ℕ∞ω) :
    (E ≃ₗᵢ[ℝ] E) →* TauCeti.Diff (𝓡 n) (sphere (0 : E) 1) m where
  toFun e := unitSphereDiffeomorph e m
  map_one' := _root_.Diffeomorph.ext fun x => by
    apply Subtype.ext
    simp
  map_mul' _ _ := _root_.Diffeomorph.ext fun x => by
    apply Subtype.ext
    simp

@[simp]
theorem unitSphereDiffHom_apply (e : E ≃ₗᵢ[ℝ] E) :
    unitSphereDiffHom (E := E) (n := n) m e = unitSphereDiffeomorph e m :=
  _root_.Diffeomorph.ext fun _ => rfl

/-- The inclusion of the linear isometry group into the diffeomorphism group of the unit sphere is
injective, so $`O(n + 1)` is realised as a subgroup of $`\operatorname{Diff}(S^n)`. -/
theorem unitSphereDiffHom_injective :
    Function.Injective (unitSphereDiffHom (E := E) (n := n) m) := by
  intro e e' h
  rw [unitSphereDiffHom_apply, unitSphereDiffHom_apply] at h
  apply _root_.LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  refine TauCeti.LinearMap.eq_of_eqOn_unitSphere fun x hx => ?_
  simpa using congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)

/-- The linear isometry group of {lean}`E` over any scalar ring {lean}`R`, for instance the unitary
group of a complex inner product space, acts on the unit sphere by $`C^m` maps, for every smoothness
exponent {lean}`m`. By the Mazur–Ulam theorem a linear isometry is real linear, so its restriction
to the sphere is that of a real linear isometry. -/
instance {R : Type*} [Semiring R] [Module R E] :
    ContMDiffConstSMul (𝓡 n) m (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) :=
  ⟨fun e ↦ (contMDiff_unitSphereEquiv e.toIsometryEquiv.toRealLinearIsometryEquiv).congr
    fun x ↦ Subtype.ext (by simp)⟩

end InnerProduct

section Continuity

/-! ### Continuity in the linear isometry

The restriction of a linear isometry to the unit sphere depends continuously on the isometry,
for the weak Whitney topology on the $`C^m` maps between the spheres.
-/

open TopologicalSpace
open scoped TauCeti.ManifoldWeakWhitney

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

variable (n) in
/-- The invertible continuous linear maps from {lean}`E` to {lean}`F`, an open subset of
{lean}`E →L[ℝ] F`. -/
private def invertibleOpens : Opens (E →L[ℝ] F) :=
  haveI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  haveI := FiniteDimensional.completeSpace ℝ E
  ⟨{T | T.IsInvertible}, ContinuousLinearMap.isOpen_setOfPred_isInvertible⟩

/-- Membership in {name}`invertibleOpens` is invertibility. -/
private theorem mem_invertibleOpens_iff {T : E →L[ℝ] F} :
    T ∈ invertibleOpens n ↔ T.IsInvertible :=
  Iff.rfl

/-- An invertible linear map does not vanish on the unit sphere. -/
private theorem apply_ne_zero_of_mem_invertibleOpens (T : invertibleOpens n (E := E) (F := F))
    (x : sphere (0 : E) 1) : (T : E →L[ℝ] F) x ≠ 0 := by
  obtain ⟨e, he⟩ := mem_invertibleOpens_iff.mp T.property
  rw [← he, ContinuousLinearEquiv.coe_coe]
  exact (map_ne_zero_iff e e.injective).mpr (ne_zero_of_mem_unit_sphere x)

/-- Apply an invertible linear map to a point of the unit sphere and renormalise, landing on the
unit sphere of the target. -/
private noncomputable def normalizedApply
    (z : invertibleOpens n (E := E) (F := F) × sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖(z.1 : E →L[ℝ] F) z.2‖⁻¹ • (z.1 : E →L[ℝ] F) z.2, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (apply_ne_zero_of_mem_invertibleOpens z.1 z.2)⟩

/-- The renormalised action is jointly $`C^m` in the invertible linear map and the point. -/
private theorem contMDiff_normalizedApply :
    ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) (𝓡 k) m
      (normalizedApply (n := n) (E := E) (F := F)) := by
  have hpair : ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) 𝓘(ℝ, (E →L[ℝ] F) × E) m
      fun z : invertibleOpens n (E := E) (F := F) × sphere (0 : E) 1 ↦
        ((z.1 : E →L[ℝ] F), (z.2 : E)) :=
    (contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd)
  have happ : ContDiff ℝ m fun p : (E →L[ℝ] F) × E ↦ p.1 p.2 :=
    isBoundedBilinearMap_apply.contDiff
  have hval : ContMDiff (𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n)) 𝓘(ℝ, F) m
      fun z ↦ (normalizedApply (n := n) (E := E) (F := F) z : F) := by
    intro z
    have hne := apply_ne_zero_of_mem_invertibleOpens z.1 z.2
    exact (((happ.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
      happ.contDiffAt).comp_contMDiffAt (hpair z)
  -- `normalizedApply` is by definition the corestriction of its underlying `F`-valued map.
  exact hval.codRestrict_sphere fun z ↦ (normalizedApply z).property

/-- The restriction to the unit sphere of a continuous family of linear isometry equivalences is
a continuous family of $`C^m` maps between the spheres, for the weak Whitney topology. Continuity of
the family is asked for in the operator-norm topology. -/
theorem _root_.Continuous.toContMDiffMap_unitSphereDiffeomorph {X : Type*} [TopologicalSpace X]
    {e : X → E ≃ₗᵢ[ℝ] F} (he : Continuous fun x ↦ ((e x).toContinuousLinearEquiv : E →L[ℝ] F)) :
    Continuous fun x ↦ (unitSphereDiffeomorph (n := n) (k := k) (e x) m).toContMDiffMap := by
  let f : C^m⟮𝓘(ℝ, E →L[ℝ] F).prod (𝓡 n), invertibleOpens n (E := E) (F := F) ×
      sphere (0 : E) 1; 𝓡 k, sphere (0 : F) 1⟯ :=
    ⟨normalizedApply, contMDiff_normalizedApply⟩
  have hlift : Continuous fun x ↦
      (⟨_, mem_invertibleOpens_iff.mpr ⟨(e x).toContinuousLinearEquiv, rfl⟩⟩ :
        invertibleOpens n (E := E) (F := F)) :=
    he.subtype_mk _
  convert (ContMDiffMap.manifoldWeakWhitneyCurry f).continuous.comp hlift using 1
  funext x
  ext y : 2
  rw [Function.comp_apply, ContMDiffMap.manifoldWeakWhitneyCurry_apply]
  simp [f, normalizedApply]

end Continuity

end LinearIsometryEquiv

namespace TauCeti

open scoped EuclideanSpace TauCeti.DiffeomorphWeakWhitney

/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)`: an orthogonal transformation
of $`\mathbb{R}^{n+1}` restricts to a diffeomorphism of the unit sphere $`S^n`, and this restriction
is a group homomorphism. It is injective by {forward}`TauCeti.orthogonalToDiffSphere_injective`. -/
noncomputable def orthogonalToDiffSphere (n : ℕ) (m : ℕ∞ω) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ →*
      Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m :=
  (LinearIsometryEquiv.unitSphereDiffHom m).comp
    Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom

/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)` sends an orthogonal
transformation to its restriction to the unit sphere. Not a simp lemma, so that {tactic}`simp` keeps
the reference inclusion folded and can apply its equations, such as those with the orthogonal
retraction in {module -checked}`TauCeti.Geometry.Diffeomorphism.Sphere.OrthogonalRetraction`. -/
theorem orthogonalToDiffSphere_apply (n : ℕ) (m : ℕ∞ω)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    orthogonalToDiffSphere n m A =
      LinearIsometryEquiv.unitSphereDiffHom m (Matrix.UnitaryGroup.toLinearIsometryEquiv A) :=
  (rfl)

/-- The diffeomorphism induced by an orthogonal matrix {lean}`A` is the restriction of the linear
isometry of {lean}`A` to the unit sphere. Not a simp lemma, for the same reason as
{name}`TauCeti.orthogonalToDiffSphere_apply`. -/
theorem coe_orthogonalToDiffSphere (n : ℕ) (m : ℕ∞ω)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ⇑(orthogonalToDiffSphere n m A) =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv A).unitSphereEquiv := by
  rw [orthogonalToDiffSphere_apply, LinearIsometryEquiv.unitSphereDiffHom_apply,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph]

/-- The diffeomorphism induced by an orthogonal matrix {lean}`A` acts on a point of the sphere, read
in $`\mathbb{R}^{n+1}`, by the linear isometry of {lean}`A`. -/
@[simp]
theorem coe_orthogonalToDiffSphere_apply (n : ℕ) (m : ℕ∞ω)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (orthogonalToDiffSphere n m A x : EuclideanSpace ℝ (Fin (n + 1))) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv A x := by
  rw [coe_orthogonalToDiffSphere, LinearIsometryEquiv.coe_unitSphereEquiv_apply]

open _root_.Matrix in
/-- In Euclidean coordinates, the diffeomorphism induced by an orthogonal matrix {lean}`A`
multiplies a point of the sphere by {lean}`A`. -/
theorem ofLp_orthogonalToDiffSphere_apply (n : ℕ) (m : ℕ∞ω)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (orthogonalToDiffSphere n m A x : EuclideanSpace ℝ (Fin (n + 1))).ofLp =
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (x : EuclideanSpace ℝ (Fin (n + 1))).ofLp := by
  rw [coe_orthogonalToDiffSphere, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]

/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)` is injective, so $`O(n + 1)` is
realised as a subgroup of $`\operatorname{Diff}(S^n)`. -/
theorem orthogonalToDiffSphere_injective (n : ℕ) (m : ℕ∞ω) :
    Function.Injective (orthogonalToDiffSphere n m) := by
  exact LinearIsometryEquiv.unitSphereDiffHom_injective.comp
    Matrix.UnitaryGroup.toLinearIsometryEquiv.injective

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)` is continuous, for the subspace
topology on the orthogonal group and the weak Whitney $`C^m` topology on the diffeomorphism group.
-/
theorem continuous_orthogonalToDiffSphere (n : ℕ) (m : ℕ∞ω) :
    Continuous (orthogonalToDiffSphere n m) := by
  refine Diffeomorph.continuous_weakWhitney_iff.mpr ?_
  simpa only [orthogonalToDiffSphere_apply, LinearIsometryEquiv.unitSphereDiffHom_apply] using
    Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.toContMDiffMap_unitSphereDiffeomorph

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)` is a closed embedding for the
weak Whitney $`C^m` topology: it is a continuous injection of the compact group $`O(n + 1)` into a
Hausdorff space. So $`O(n + 1)` is homeomorphic to its image in $`\operatorname{Diff}(S^n)`. -/
theorem isClosedEmbedding_orthogonalToDiffSphere (n : ℕ) (m : ℕ∞ω) :
    Topology.IsClosedEmbedding (orthogonalToDiffSphere n m) :=
  (continuous_orthogonalToDiffSphere n m).isClosedEmbedding
    (orthogonalToDiffSphere_injective n m)

/-- The reference inclusion $`O(n + 1) \to \operatorname{Diff}(S^n)`, packaged as a continuous map.
-/
noncomputable def continuousOrthogonalToDiffSphere (n : ℕ) (m : ℕ∞ω) :
    ContinuousMap (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
      (Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :=
  ⟨orthogonalToDiffSphere n m, continuous_orthogonalToDiffSphere n m⟩

@[simp]
theorem continuousOrthogonalToDiffSphere_apply (n : ℕ) (m : ℕ∞ω)
    (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    continuousOrthogonalToDiffSphere n m A = orthogonalToDiffSphere n m A :=
  by
    -- `ContinuousMap` application does not unfold this bundled definition automatically;
    -- expose the underlying map before closing the resulting reflexive equality.
    change orthogonalToDiffSphere n m A = orthogonalToDiffSphere n m A
    rfl

end TauCeti
