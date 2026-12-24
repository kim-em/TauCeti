/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The isotropy algebra on the symplectic slice and the slice moment map

Let a Lie group $`G` act smoothly on a finite-dimensional boundaryless manifold $`M` with a
nondegenerate two-form $`\sigma`, and let the stabilizer $`H = G_p` of a point $`p` preserve
$`\sigma`. Write $`W = \mathfrak{g} \cdot p` for the orbit tangent space, $`W^{\sigma}` for its
$`\sigma_p`-orthogonal and

$`V = W^{\sigma} / (W \cap W^{\sigma})`

for the symplectic slice ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice`), with its
reduced symplectic form $`\omega_V`. The group $`H` acts on $`V` by linear symplectomorphisms
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`). This file constructs
the corresponding action of the isotropy algebra $`\mathfrak{h} = \mathfrak{g}_p` and its quadratic
moment map

$`\mu_V : V \to \mathfrak{h}^*`, $`\mu_V(v)(\xi) = \tfrac{1}{2} \omega_V(\xi v, v)`,

the moment map of the slice in the local normal form $`G \times_H (\mathfrak{m}^* \times V)` of a
Hamiltonian action near the orbit of $`p`.

An element $`\xi \in \mathfrak{h}` acts on $`T_p M` by the generator $`A_{\xi}` of the one-parameter
group $`t \mapsto d(\exp(t \xi))_p` ({name}`TauCeti.isotropyLinearization`). Each
$`d(\exp (t \xi))_p` preserves $`\sigma_p` and $`W^{\sigma}`, so differentiating at $`t = 0`:

* $`A_{\xi}` is skew-adjoint for $`\sigma_p`, $`\sigma_p(A_{\xi} u, v) = -\sigma_p(u, A_{\xi} v)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_isotropyLinearization_apply`);
* $`A_{\xi}` preserves $`W^{\sigma}`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isotropyLinearization_apply_mem_orthogonal`).

Hence $`\xi \mapsto A_{\xi}` descends to a linear map $`\mathfrak{h} \to sp(V, \omega_V)`,
$`\xi \mapsto ([u] \mapsto [A_{\xi} u])`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceIsotropyAction`, through
{name}`TauCeti.SymplecticForm.reducedSpaceSkewAdjoint`), and $`\mu_V` is the linear symplectic
moment map {name}`TauCeti.SymplecticForm.linearMomentMap` composed with it
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceMomentMap`). It has the two
properties of a moment map:

* *The moment equation* $`d\mu_V^{\xi} = \iota_{\xi v} \omega_V`. Since $`\xi` acts skew-adjointly,
  $`\mu_V^{\xi}` is a quadratic form whose polarization is $`\omega_V(\xi v, w)`
  ({name}`TauCeti.SymplecticForm.linearMomentMap_add`), so the derivative of $`\mu_V^{\xi}` at $`v`
  in the direction $`w` is $`\omega_V(\xi v, w)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_symplecticSliceMomentMap_add_smul`).
  This is stated along lines, as $`V` carries no preferred norm.
* *$`H`-equivariance.* Let $`h \in H` and $`\xi, \eta \in \mathfrak{h}` with
  $`\eta = \operatorname{Ad}_h \xi`. Then $`dh_p \circ A_{\xi} = A_{\eta} \circ dh_p`
  ({name}`TauCeti.tangentRepresentation_comp_isotropyLinearization`), so $`h` intertwines the
  actions of $`\xi` and $`\eta` on $`V`, and as $`h` preserves $`\omega_V`,
  $`\mu_V(h v)(\eta) = \mu_V(v)(\xi)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceMomentMap_symplecticSliceRepresentation`).
  The element $`\eta` of $`\mathfrak{h}` is supplied by the caller; this file does not prove that
  $`\operatorname{Ad}_h` preserves $`\mathfrak{h}`, nor define a coadjoint action of $`H` on
  $`\mathfrak{h}^*`.

No moment map on $`M`, no closedness of $`\sigma` and no compactness of $`H` is used.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isotropySkewAdjoint` applied to hσ and hσG: the
  linear map $`\mathfrak{h} \to sp(T_p M, \sigma_p)`, $`\xi \mapsto A_{\xi}`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceIsotropyAction` applied to hσ and
  hσG: the linear map $`\mathfrak{h} \to sp(V, \omega_V)`, $`\xi \mapsto ([u] \mapsto [A_{\xi} u])`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceMomentMap` applied to hσ and hσG:
  the slice moment map $`\mu_V : V \to \mathfrak{h}^*`,
  $`\mu_V(v)(\xi) = \tfrac{1}{2} \omega_V(\xi v, v)`.

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics* (Jerusalem, 1982), Math. Phys. Stud. 6, Reidel, 1984,
  161–175.
* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 7.1 (the symplectic slice and its moment map).
-/

public noncomputable section

open MulAction Filter
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [T2Space G] [BoundarylessManifold I G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {p : M} (hσ : σ.IsNondegenerate)
  (hσG : ∀ g ∈ stabilizer G p, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [T2Space M] in
include I in
variable (I G I' p) in
/-- Every element of the stabilizer of {lean}`p` acts differentiably at {lean}`p`, the
differentiability hypothesis of {name}`TauCeti.tangentRepresentation`. -/
private theorem mdifferentiableAt_smul_of_mem_stabilizer :
    ∀ g ∈ stabilizer G p, MDifferentiableAt I' I' (fun y : M ↦ g • y) p :=
  fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g p

include hσG

/-! ### The isotropy algebra on $`(T_p M, \sigma_p)` -/

/-- *The isotropy algebra acts skew-adjointly.* If the stabilizer of {lean}`p` preserves a
nondegenerate two-form {lean}`σ`, then for {lean}`ξ` in the isotropy algebra of {lean}`p` the
generator $`A_{\xi}` of $`t \mapsto d(\exp(t \xi))_p` is skew-adjoint for $`\sigma_p`:
$`\sigma_p(A_{\xi} u, v) = -\sigma_p(u, A_{\xi} v)`. This is the derivative at $`t = 0` of
$`\sigma_p(d(\exp (t \xi))_p u, d(\exp (t \xi))_p v) = \sigma_p(u, v)`. -/
theorem symplecticFormAt_isotropyLinearization_apply
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) (u v : TangentSpace I' p) :
    hσ.symplecticFormAt p (isotropyLinearization I' p ξ u) v =
      -hσ.symplecticFormAt p u (isotropyLinearization I' p ξ v) := by
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have hd := mdifferentiableAt_smul_of_mem_stabilizer I G I' p
  -- The computation takes place in the model space `E'`.
  let B : LinearMap.BilinForm ℝ E' := (hσ.symplecticFormAt p).toBilinForm
  let A : E' →L[ℝ] E' := isotropyLinearization I' p ξ
  let D : ℝ → E' →L[ℝ] E' := fun t ↦
    mfderiv I' I' (fun y : M ↦ mulInvariantExp (t • (ξ : GroupLieAlgebra I G)) • y) p
  let u' : E' := u
  let v' : E' := v
  -- `t ↦ σ_p(d(exp (t ξ))_p u, d(exp (t ξ))_p v)` is constant.
  have hconst (t : ℝ) : B.toContinuousBilinearMap (D t u') (D t v') = B u' v' := by
    have h := hσ.symplecticFormAt_tangentRepresentation hσG hd
      ⟨_, mulInvariantExp_smul_mem_stabilizer ξ t⟩ u v
    rw [tangentRepresentation_apply] at h
    exact h
  -- At `t = 0` the differential is the identity.
  have hD0 (w : E') : D 0 w = w := by
    have h1 : (⟨_, mulInvariantExp_smul_mem_stabilizer ξ 0⟩ : stabilizer G p) = 1 :=
      Subtype.ext (by simp [mulInvariantExp_zero])
    have h := congrArg (fun g ↦ tangentRepresentation hd g w) h1
    simp only [map_one] at h
    rw [tangentRepresentation_apply] at h
    exact h
  have h0 : B.toContinuousBilinearMap (A u') (D 0 v') +
      B.toContinuousBilinearMap (D 0 u') (A v') = 0 :=
    B.toContinuousBilinearMap.apply_add_apply_eq_zero_of_const
      (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply ξ u')
      (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply ξ v') hconst
  rw [hD0, hD0, LinearMap.toContinuousBilinearMap_apply,
    LinearMap.toContinuousBilinearMap_apply] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- *The isotropy algebra preserves the symplectic complement of the orbit.* If the stabilizer of
{lean}`p` preserves a nondegenerate two-form {lean}`σ`, then for {lean}`ξ` in the isotropy algebra
of {lean}`p` the generator $`A_{\xi}` of $`t \mapsto d(\exp(t \xi))_p` maps the
$`\sigma_p`-orthogonal $`W^{\sigma}` of the orbit tangent space into itself. -/
theorem isotropyLinearization_apply_mem_orthogonal
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) {u : TangentSpace I' p}
    (hu : u ∈ (hσ.symplecticFormAt p).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent p)) :
    isotropyLinearization I' p ξ u ∈ (hσ.symplecticFormAt p).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent p) := by
  have hd := mdifferentiableAt_smul_of_mem_stabilizer I G I' p
  let S : Submodule ℝ E' := (hσ.symplecticFormAt p).orthogonal
    ((InfinitesimalAction.fundamental I G I' M).orbitTangent p)
  refine isotropyLinearization_apply_mem_of_forall_mem (S := S) ξ
    (Submodule.isClosed_of_finiteDimensional S) fun t ↦ ?_
  have h := hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG hd
    ⟨_, mulInvariantExp_smul_mem_stabilizer ξ t⟩ hu
  rw [tangentRepresentation_apply] at h
  exact h

/-- The isotropy algebra of {lean}`p` acting on $`T_p M` by the skew-adjoint endomorphisms
$`A_{\xi}` of $`\sigma_p`, where $`A_{\xi}` is the generator of $`t \mapsto d(\exp(t \xi))_p`. -/
def isotropySkewAdjoint :
    (InfinitesimalAction.fundamental I G I' M).isotropy p →ₗ[ℝ]
      skewAdjointLieSubalgebra (hσ.symplecticFormAt p).toBilinForm :=
  LinearMap.codRestrict (hσ.symplecticFormAt p).toBilinForm.skewAdjointSubmodule
    ((ContinuousLinearMap.coeLM ℝ : (E' →L[ℝ] E') →ₗ[ℝ] E' →ₗ[ℝ] E').comp
      (isotropyLinearization I' p)) fun ξ ↦
      (LinearMap.mem_skewAdjointSubmodule _).2 fun u v ↦
        (hσ.symplecticFormAt_isotropyLinearization_apply hσG ξ u v).trans (map_neg _ _).symm

/-- The isotropy algebra acts on $`T_p M` by $`u \mapsto A_{\xi} u`. -/
@[simp]
theorem coe_isotropySkewAdjoint_apply
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) (u : TangentSpace I' p) :
    (isotropySkewAdjoint hσ hσG ξ : Module.End ℝ (TangentSpace I' p)) u =
      isotropyLinearization I' p ξ u :=
  LinearMap.congr_fun (LinearMap.codRestrict_apply _ _ ξ) u

/-- The endomorphism of $`T_p M` by which {lean}`ξ` acts is the linearized isotropy action
$`A_{\xi}`. -/
theorem coe_isotropySkewAdjoint
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) :
    (isotropySkewAdjoint hσ hσG ξ : Module.End ℝ (TangentSpace I' p)) =
      ((isotropyLinearization I' p ξ : E' →ₗ[ℝ] E') : Module.End ℝ (TangentSpace I' p)) :=
  LinearMap.ext (coe_isotropySkewAdjoint_apply hσ hσG ξ)

/-! ### The isotropy algebra on the symplectic slice -/

/-- *The isotropy algebra acts on the symplectic slice.* If the stabilizer of {lean}`p` preserves a
nondegenerate two-form {lean}`σ`, the isotropy algebra $`\mathfrak{h}` of {lean}`p` acts on the
symplectic slice $`V = W^{\sigma} / (W \cap W^{\sigma})` by skew-adjoint endomorphisms of its
reduced form, $`\xi \mapsto ([u] \mapsto [A_{\xi} u])`, where $`A_{\xi}` is the generator of
$`t \mapsto d(\exp(t \xi))_p`. It is the infinitesimal counterpart of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`. -/
def symplecticSliceIsotropyAction :
    (InfinitesimalAction.fundamental I G I' M).isotropy p →ₗ[ℝ]
      skewAdjointLieSubalgebra ((hσ.symplecticFormAt p).reduction
        ((hσ.symplecticFormAt p).orthogonal
          ((InfinitesimalAction.fundamental I G I' M).orbitTangent p))).toBilinForm :=
  (hσ.symplecticFormAt p).reducedSpaceSkewAdjoint (isotropySkewAdjoint hσ hσG) _ fun ξ u hu ↦ by
    rw [coe_isotropySkewAdjoint_apply]
    exact hσ.isotropyLinearization_apply_mem_orthogonal hσG ξ hu

/-- The isotropy algebra acts on the symplectic slice by $`[u] \mapsto [A_{\xi} u]`. -/
@[simp]
theorem symplecticSliceIsotropyAction_mk
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p)
    (u : (hσ.symplecticFormAt p).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent p)) :
    (hσ.symplecticSliceIsotropyAction hσG ξ :
        Module.End ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p))
        (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨isotropyLinearization I' p ξ (u : TangentSpace I' p),
        hσ.isotropyLinearization_apply_mem_orthogonal hσG ξ u.property⟩ := by
  rw [symplecticSliceIsotropyAction, SymplecticForm.reducedSpaceSkewAdjoint_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (coe_isotropySkewAdjoint_apply hσ hσG ξ u))

/-- *Equivariance of the slice action.* For {lean}`g` in the stabilizer of {lean}`p` and
$`\eta = \operatorname{Ad}_g \xi`, the action of {lean}`g` on the symplectic slice intertwines the
actions of {lean}`ξ` and {lean}`η`: $`g(\xi v) = \eta(g v)`. -/
theorem symplecticSliceRepresentation_symplecticSliceIsotropyAction (g : stabilizer G p)
    (ξ η : (InfinitesimalAction.fundamental I G I' M).isotropy p)
    (hη : (η : GroupLieAlgebra I G) = Lie.tangentAd (I := I) (g : G) ξ)
    (v : hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p) :
    hσ.symplecticSliceRepresentation hσG g
        ((hσ.symplecticSliceIsotropyAction hσG ξ :
          Module.End ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p)) v) =
      (hσ.symplecticSliceIsotropyAction hσG η :
          Module.End ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p))
        (hσ.symplecticSliceRepresentation hσG g v) := by
  induction v using Submodule.Quotient.induction_on with
  | H u =>
    rw [symplecticSliceIsotropyAction_mk, symplecticSliceRepresentation_mk,
      symplecticSliceRepresentation_mk, symplecticSliceIsotropyAction_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact DFunLike.congr_fun (tangentRepresentation_comp_isotropyLinearization _ g ξ η hη)
      (u : TangentSpace I' p)

/-! ### The slice moment map -/

/-- The *slice moment map* $`\mu_V : V \to \mathfrak{h}^*`,
$`\mu_V(v)(\xi) = \tfrac{1}{2} \omega_V(\xi v, v)`, of the action of the isotropy algebra
$`\mathfrak{h}` of {lean}`p` on the symplectic slice $`V`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceIsotropyAction`): the linear symplectic
moment map of $`(V, \omega_V)` restricted along that action. -/
def symplecticSliceMomentMap (v : hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p) :
    Module.Dual ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy p) :=
  (((hσ.symplecticFormAt p).reduction ((hσ.symplecticFormAt p).orthogonal
    ((InfinitesimalAction.fundamental I G I' M).orbitTangent p))).linearMomentMap v).comp
      (hσ.symplecticSliceIsotropyAction hσG)

/-- $`\mu_V(v)(\xi) = \tfrac{1}{2} \omega_V(\xi v, v)`. -/
@[simp]
theorem symplecticSliceMomentMap_apply
    (v : hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p)
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) :
    hσ.symplecticSliceMomentMap hσG v ξ =
      (hσ.symplecticFormAt p).reduction ((hσ.symplecticFormAt p).orthogonal
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent p))
          ((hσ.symplecticSliceIsotropyAction hσG ξ :
            Module.End ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p)) v) v /
        2 := by
  rw [symplecticSliceMomentMap, LinearMap.comp_apply, SymplecticForm.linearMomentMap_apply]

/-- *The moment equation of the slice moment map.* The derivative of $`\mu_V^{\xi}` at {lean}`v` in
the direction {lean}`w` is $`\omega_V(\xi v, w)`, that is, $`d\mu_V^{\xi} = \iota_{\xi v} \omega_V`.
-/
theorem hasDerivAt_symplecticSliceMomentMap_add_smul
    (v w : hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p)
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) :
    HasDerivAt (fun t : ℝ ↦ hσ.symplecticSliceMomentMap hσG (v + t • w) ξ)
      ((hσ.symplecticFormAt p).reduction ((hσ.symplecticFormAt p).orthogonal
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent p))
          ((hσ.symplecticSliceIsotropyAction hσG ξ :
            Module.End ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p)) v) w)
      0 := by
  simp only [symplecticSliceMomentMap, LinearMap.comp_apply]
  exact SymplecticForm.hasDerivAt_linearMomentMap_add_smul _ v w _

/-- *Equivariance of the slice moment map.* For {lean}`g` in the stabilizer of {lean}`p` and
$`\xi, \eta` in the isotropy algebra with $`\eta = \operatorname{Ad}_g \xi`,
$`\mu_V(g v)(\eta) = \mu_V(v)(\xi)`. -/
theorem symplecticSliceMomentMap_symplecticSliceRepresentation (g : stabilizer G p)
    (ξ η : (InfinitesimalAction.fundamental I G I' M).isotropy p)
    (hη : (η : GroupLieAlgebra I G) = Lie.tangentAd (I := I) (g : G) ξ)
    (v : hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) p) :
    hσ.symplecticSliceMomentMap hσG (hσ.symplecticSliceRepresentation hσG g v) η =
      hσ.symplecticSliceMomentMap hσG v ξ := by
  rw [symplecticSliceMomentMap_apply, symplecticSliceMomentMap_apply,
    ← symplecticSliceRepresentation_symplecticSliceIsotropyAction hσ hσG g ξ η hη,
    (hσ.isSymplectomorphism_symplecticSliceRepresentation hσG g).apply]

end TauCeti.SmoothTwoForm.IsNondegenerate
