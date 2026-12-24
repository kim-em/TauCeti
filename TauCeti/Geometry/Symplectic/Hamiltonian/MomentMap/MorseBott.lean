/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.Bott.Intrinsic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Hessian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Components of a moment map are Morse–Bott

Let a Lie group $`G` act smoothly on a manifold $`M` with a nondegenerate two-form $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*`, and let $`\xi \in \mathfrak{g}`. Write $`T_{\xi}` for the
closure of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` ({name}`TauCeti.Lie.closedOneParameterSubgroup`
applied to ξ). The critical set of the component $`\mu^{\xi} = \langle\mu, \xi\rangle` is the
fixed-point set $`M^{T_{\xi}}`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints`), and at a critical point
$`p` the null space of the Hessian of $`\mu^{\xi}` is the space of tangent vectors fixed by the
differentials of all elements of $`T_{\xi}`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_zero_iff`), the fixed tangent
subspace {name}`TauCeti.fixedTangentSubspace`. This file proves that $`\mu^{\xi}` is a *Morse–Bott
function* when $`T_{\xi}` preserves a smooth Riemannian metric, for instance when $`G` is compact
and $`M` is σ-compact: for manifolds modelled on a finite-dimensional real vector space (model
$`\mathcal{I}(\mathbb{R}, E')`), its critical set is a disjoint union of embedded submanifolds,
along each of which the null space of the Hessian is exactly the tangent space. Unqualified names
below are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

The submanifolds come from the fixed locus of a group of isometries. When $`T_{\xi}` preserves a
smooth Riemannian metric, the points of $`M^{T_{\xi}}` whose fixed tangent subspace has dimension
$`d` form an embedded submanifold $`M^{T_{\xi}}_d` whose tangent space at each point is that fixed
tangent subspace ({name}`TauCeti.exists_isSmoothEmbedding_fixedPointsOfFinrank`), and these sets
partition $`M^{T_{\xi}}` ({name}`TauCeti.iUnion_fixedPointsOfFinrank`,
{name}`TauCeti.pairwise_disjoint_fixedPointsOfFinrank`). Comparing the two descriptions of the fixed
tangent subspace, each $`M^{T_{\xi}}_d` is a nondegenerate critical submanifold of $`\mu^{\xi}`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank)}`exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank`),
and so is every subset of $`M^{T_{\xi}}_d` which is open in $`M^{T_{\xi}}`, such as a connected
component of the critical set or a union of orbits of a group commuting with $`T_{\xi}` that is open
in $`M^{T_{\xi}}`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank)}`exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank`).
The comparison itself holds for every smooth embedding into $`M^{T_{\xi}}` whose tangent images
contain the fixed tangent subspaces
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le)}`isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le`).

For a compact group $`G` acting on a σ-compact manifold, averaging a Riemannian metric over $`G`
gives an invariant one ({name}`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`), so no
metric needs to be supplied: every component of the moment map of a compact symplectic action, in
particular of a Hamiltonian torus action, is Morse–Bott
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace)}`exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace`).
Since the sets $`M^{T_{\xi}}_d` partition the critical set, every critical point lies on one of
these critical submanifolds, so $`\mu^{\xi}` is then a Morse–Bott function in the intrinsic sense of
{name}`TauCeti.IsMorseBott`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isMorseBott)}`isMorseBott`): near each critical
point a smooth chart flattens the critical set onto a linear subspace, whose preimage under the
derivative of the chart is the kernel of the Hessian. By
{name}`TauCeti.IsMorseBott.exists_isMorseBottFamily`, the connected components of $`M^{T_{\xi}}`
then form a Morse–Bott family of $`\mu^{\xi}`, to which the Morse–Bott inequalities and the Euler
characteristic formula apply. For a torus $`T` and a generic $`\xi`, $`T_{\xi} = T`; when
$`T_{\xi} = G`, the critical submanifolds are the sets $`M^G_d`, the unions of the $`d`-dimensional
components of the fixed-point set $`M^G`.

For a compact group acting by symplectomorphisms on a σ-compact manifold, the Morse index and the
coindex of $`\mu^{\xi}` at every critical point $`p` are even
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex)}`even_manifoldMorseIndex`,
{forward (full := TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex_neg)}`even_manifoldMorseIndex_neg`).
The Hessian at $`p` is $`\sigma_p(A v, w)` for the infinitesimal isotropy action $`A` of $`\xi` on
$`T_p M` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_deriv`). Being the
derivative of a curve of symplectic maps commuting with an invariant compatible complex structure
$`J_p`, $`A` lies in $`sp(T_p M, \sigma_p)` and is complex linear for $`J_p`, as is the linearized
action of every element of the isotropy algebra of $`p`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap)}`exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), so it rotates the planes of a
Darboux basis and its quadratic Hamiltonian has indices of inertia twice the numbers of its negative
and positive rotation frequencies
({name}`TauCeti.SymplecticForm.even_sigNeg_hamiltonianEndEquiv_symm`).

The critical submanifolds $`M^{T_{\xi}}_d` can be refined by a symmetry. A closed subgroup $`Z` of a
compact $`G` commuting with $`T_{\xi}` maps each $`M^{T_{\xi}}_d` to itself
({name}`TauCeti.smul_mem_fixedPointsOfFinrank_iff`), and its orbits are compact. If it has finitely
many orbits on the critical set, each of them is therefore open in the part $`M^{T_{\xi}}_d`
containing it, so it is again a Morse–Bott critical submanifold of $`\mu^{\xi}`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_orbit)}`exists_isNondegenerateCriticalSubmanifold_orbit`).
On a coadjoint orbit this applies to the adjoint stabilizer of $`\xi` and the orbits of critical
points of a height.

Neither closedness of $`\sigma`, equivariance of $`\mu` nor compactness of $`M` is used.

## Main results

Unless otherwise noted, declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le)}`isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le`:
  a smooth embedding into $`M^{T_{\xi}}` whose tangent images contain the fixed tangent subspaces of
  $`T_{\xi}` is a Morse–Bott critical submanifold of $`\mu^{\xi}`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_iUnion_fixedPointsOfFinrank)}`criticalPoints_eq_iUnion_fixedPointsOfFinrank`:
  the critical set of $`\mu^{\xi}` is the union of the sets $`M^{T_{\xi}}_d`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank)}`exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank`:
  if $`T_{\xi}` acts by isometries of a smooth metric, each subset of $`M^{T_{\xi}}_d` open in
  $`M^{T_{\xi}}` is a Morse–Bott critical submanifold of $`\mu^{\xi}`, with tangent spaces the fixed
  tangent subspaces.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank)}`exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank`:
  in particular so is each $`M^{T_{\xi}}_d`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank_of_compactSpace)}`exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank_of_compactSpace`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace)}`exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace`:
  the same for a compact group acting on a σ-compact manifold, without a metric.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isMorseBott)}`isMorseBott`: for a compact
  group acting on a σ-compact manifold modelled on a finite-dimensional space, every component
  $`\mu^{\xi}` is a Morse–Bott function.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isNondegenerateCriticalSubmanifold_orbit)}`exists_isNondegenerateCriticalSubmanifold_orbit`:
  if a closed subgroup commuting with $`T_{\xi}` has finitely many orbits on the critical set of
  $`\mu^{\xi}`, each of these orbits is a Morse–Bott critical submanifold of $`\mu^{\xi}`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex)}`even_manifoldMorseIndex`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex_neg)}`even_manifoldMorseIndex_neg`:
  for a compact group acting by symplectomorphisms on a σ-compact manifold, the index and the
  coindex of $`\mu^{\xi}` at every critical point are even.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap)}`exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: for a compact group preserving
  $`\sigma`, the linearized isotropy action at $`p` lies in $`sp(T_p M, \sigma_p)` and is complex
  linear for a complex structure compatible with $`\sigma_p`.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the components of the moment map are Morse–Bott functions).
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513, § 3.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
-/

public section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [CompleteSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M}

/-- *The linearized isotropy action is complex linear for an invariant complex structure.* Let a
compact group act on a σ-compact manifold, preserving a nondegenerate two-form {lean}`σ`. Then
$`T_p M` has a complex structure $`J`, compatible with $`\sigma_p`, such that for every $`\xi` in
the isotropy algebra of {lean}`p` the linearized isotropy action $`A_{\xi}`
({name}`TauCeti.isotropyLinearization`) lies in $`sp(T_p M, \sigma_p)` and is complex linear for
$`J`. Here $`J` is the value at {lean}`p` of an invariant compatible almost complex structure. -/
theorem exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
      σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
    (p : M) :
    ∃ J : AlmostComplexStructure (TangentSpace I' p), (hσ.symplecticFormAt p).Compatible J ∧
      ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p,
        ((isotropyLinearization I' p ξ : E' →ₗ[ℝ] E') : Module.End ℝ (TangentSpace I' p)) ∈
            skewAdjointLieSubalgebra (hσ.symplecticFormAt p).toBilinForm ∧
          IsComplexLinearMap J J
            ((isotropyLinearization I' p ξ : E' →ₗ[ℝ] E') : Module.End ℝ (TangentSpace I' p)) := by
  obtain ⟨J, hJ, hJG⟩ := hσ.exists_compatible_mfderiv_smul_apply_of_compactSpace (IG := I) hσG
  -- Every element of `G`, in particular of the stabilizer of `p`, preserves `σ`.
  have hσp (g : G) (_ : g ∈ MulAction.stabilizer G p) : SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ :=
    SmoothBundleForm.ext_eval₂ fun x u v ↦ by rw [SmoothForm.eval₂_mpullback]; exact hσG g x u v
  refine ⟨J.almostComplexStructureAt p, hJ.compatibleAt p, fun ξ ↦ ⟨?_, ?_⟩⟩
  · exact hσ.coe_isotropySkewAdjoint hσp ξ ▸ (hσ.isotropySkewAdjoint hσp ξ).property
  · refine (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_
    rw [J.almostComplexStructureAt_apply, J.almostComplexStructureAt_apply]
    refine isotropyLinearization_apply_apply_eq_of_forall_mem_stabilizer ξ (J.toEndomorphism p)
      (fun g hg u ↦ ?_) v
    have := hJG g p u
    rwa [hg] at this

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}

omit [T2Space G] [IsTopologicalGroup G] [I'.Boundaryless] [T2Space M] in
/-- At a critical point of $`\mu^{\xi}`, the fundamental vector field $`\xi_M` vanishes. -/
private theorem fundamentalVectorField_eq_zero_of_mem_criticalPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {p : M} (hp : p ∈ criticalPoints I' fun y ↦ μ y ξ) : fundamentalVectorField I' ξ p = 0 := by
  rw [← InfinitesimalAction.fundamental_apply]
  exact (h.mem_criticalPoints_iff (hσ.nondegenerate_bilinFormAt _) ξ).1 hp

/-- *A moment map component is Morse–Bott along the fixed submanifolds of $`T_{\xi}`.* Let {lean}`i`
be a smooth embedding whose points are fixed by the closure $`T_{\xi}` of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, and whose tangent image at each point contains the tangent
vectors fixed by the differentials of all elements of $`T_{\xi}`. Then {lean}`i` is a nondegenerate
critical submanifold of the component $`\mu^{\xi}`. -/
theorem isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsNondegenerate) {E'' H'' S : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} [TopologicalSpace S]
    [ChartedSpace H'' S] {n : ℕ∞ω} {i : SmoothEmbedding J I' n S M}
    (hfix : ∀ s, i s ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M)
    (hle : ∀ s, fixedTangentSubspace I' (Lie.closedOneParameterSubgroup ξ) (i s) ≤
      LinearMap.range (mfderiv J I' i s).toLinearMap) :
    i.IsNondegenerateCriticalSubmanifold fun y ↦ μ y ξ := by
  have hcrit (s : S) : i s ∈ criticalPoints I' fun y ↦ μ y ξ := by
    rw [h.criticalPoints_eq_fixedPoints hσ]
    exact hfix s
  refine ⟨⟨fun s ↦ (h.contMDiff ξ (i s)).of_le (by simp), hcrit⟩, fun s v hv ↦ hle s ?_⟩
  rw [mem_fixedTangentSubspace_iff_of_mem_fixedPoints (hfix s)]
  exact fun g ↦ (h.criticalHessian_apply_eq_zero_iff hσ
    (h.fundamentalVectorField_eq_zero_of_mem_criticalPoints hσ (hcrit s)) v).1 hv g g.property

/-- *The critical set of $`\mu^{\xi}` is the union of the fixed sets $`M^{T_{\xi}}_d`*, the points
fixed by the closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` at which the fixed
tangent subspace of $`T_{\xi}` has dimension $`d`. -/
theorem criticalPoints_eq_iUnion_fixedPointsOfFinrank
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsNondegenerate) (ξ : GroupLieAlgebra I G) :
    criticalPoints I' (fun y ↦ μ y ξ) =
      ⋃ d, fixedPointsOfFinrank I' (Lie.closedOneParameterSubgroup ξ) M d := by
  rw [h.criticalPoints_eq_fixedPoints hσ, iUnion_fixedPointsOfFinrank]

section Index

variable [CompactSpace G] [SigmaCompactSpace M]

/-- At a critical point {lean}`p` of $`\mu^{\xi}`, for a compact group acting by symplectomorphisms
on a σ-compact manifold, the Hessian of $`\mu^{\xi}` is twice the quadratic Hamiltonian of an
element $`A` of $`sp(T_p M, \sigma_p)` which is complex linear for a complex structure compatible
with $`\sigma_p`. Here $`A` is the infinitesimal isotropy action of {lean}`ξ` at {lean}`p`, and the
complex structure is the value at {lean}`p` of an invariant compatible one. -/
private theorem exists_toQuadraticMap_criticalHessian_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
      σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
    {p : M} (hp : p ∈ criticalPoints I' fun y ↦ μ y ξ) :
    ∃ (J : AlmostComplexStructure (TangentSpace I' p))
      (A : skewAdjointLieSubalgebra (hσ.symplecticFormAt p).toBilinForm),
      (hσ.symplecticFormAt p).Compatible J ∧
        IsComplexLinearMap J J (A : Module.End ℝ (TangentSpace I' p)) ∧
        (criticalHessian I' (fun y ↦ μ y ξ) p).toBilinForm.toQuadraticMap =
          (2 : ℝ) • (hσ.symplecticFormAt p).hamiltonianEndEquiv.symm A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  -- At the critical point `p`, `ξ` lies in the isotropy algebra and acts on `T_p M` by `A_ξ`.
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy p :=
    (h.mem_criticalPoints_iff_mem_isotropy (hσ.nondegenerate_bilinFormAt p) ξ).1 hp
  obtain ⟨J, hJ, hA⟩ :=
    hσ.exists_compatible_forall_mem_skewAdjointLieSubalgebra_isComplexLinearMap (I := I) hσG p
  refine ⟨J, ⟨_, (hA ⟨ξ, hξ⟩).1⟩, hJ, (hA ⟨ξ, hξ⟩).2, ?_⟩
  -- The Hessian is `σ_p(A v, v)`, twice the quadratic Hamiltonian `½ σ_p(A v, v)` of `A`.
  ext v
  have hH : criticalHessian I' (fun y ↦ μ y ξ) p v v =
      σ.eval₂ p (isotropyLinearization I' p ⟨ξ, hξ⟩ v) v :=
    h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ ⟨ξ, hξ⟩ v v
  rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply, hH,
    smul_apply, SymplecticForm.hamiltonianEndEquiv_symm_apply_apply,
    SymplecticForm.linearMomentMap_apply, hσ.symplecticFormAt_apply, smul_eq_mul,
    mul_div_cancel₀ _ two_ne_zero]
  -- The element of `sp(T_p M, σ_p)` is `A_ξ` coerced to a linear map; `coe_coe` drops the
  -- coercion.
  exact congrArg (σ.eval₂ p · v)
    (congrFun (ContinuousLinearMap.coe_coe (isotropyLinearization I' p ⟨ξ, hξ⟩)) v).symm

/-- *Moment map components have even Morse index.* For a compact Lie group acting smoothly by
symplectomorphisms of a σ-compact manifold, with moment map {lean}`μ`, the Morse index of the
component $`\mu^{\xi}` at every critical point is even. -/
theorem even_manifoldMorseIndex
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
      σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
    {p : M} (hp : p ∈ criticalPoints I' fun y ↦ μ y ξ) :
    Even (manifoldMorseIndex I' (fun y ↦ μ y ξ) p) := by
  obtain ⟨J, A, hJ, hA, hQ⟩ := h.exists_toQuadraticMap_criticalHessian_eq hσ hσG hp
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian, hQ,
    QuadraticForm.sigNeg_smul_of_pos _ two_pos]
  exact SymplecticForm.even_sigNeg_hamiltonianEndEquiv_symm hJ A hA

/-- *Moment map components have even coindex.* For a compact Lie group acting smoothly by
symplectomorphisms of a σ-compact manifold, with moment map {lean}`μ`, the Morse index of
$`-\mu^{\xi}`, the coindex of $`\mu^{\xi}`, at every critical point is even. -/
theorem even_manifoldMorseIndex_neg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
      σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
    {p : M} (hp : p ∈ criticalPoints I' fun y ↦ μ y ξ) :
    Even (manifoldMorseIndex I' (-fun y ↦ μ y ξ) p) := by
  obtain ⟨J, A, hJ, hA, hQ⟩ := h.exists_toQuadraticMap_criticalHessian_eq hσ hσG hp
  rw [manifoldMorseIndex_neg_eq_sigPos_criticalHessian, hQ,
    QuadraticForm.sigPos_smul_of_pos _ two_pos]
  exact SymplecticForm.even_sigPos_hamiltonianEndEquiv_symm hJ A hA

end Index

end General

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}

/-- *Open parts of the critical set of a single dimension are Morse–Bott.* Suppose that the closure
$`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` acts by isometries of a smooth Riemannian
metric. Let {lean}`s` be a subset of the fixed set $`M^{T_{\xi}}`, the critical set of $`\mu^{\xi}`,
which is open in it and at whose points the fixed tangent subspace of $`T_{\xi}` has dimension
{lean}`d`. For every subspace {lean}`L` of the model of dimension {lean}`d`, {lean}`s` is a smooth
manifold modelled on {lean}`L` whose inclusion into {lean}`M` is a smooth embedding and a
nondegenerate critical submanifold of the component $`\mu^{\xi}`, with tangent image at each point
the fixed tangent subspace of $`T_{\xi}`. -/
theorem exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ g ∈ Lie.closedOneParameterSubgroup ξ, ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E') x),
      inner ℝ (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x u) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x w) =
        inner ℝ u w)
    {s : Set M} {d : ℕ} {L : Submodule ℝ E'} (hL : Module.finrank ℝ L = d)
    (hsd : s ⊆ fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d)
    (hs : IsOpen ((↑) ⁻¹' s : Set (MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M))) :
    ∃ C : ChartedSpace L s, letI := C
      IsManifold 𝓘(ℝ, L) ∞ s ∧
        ∃ hi : IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E') ∞ (Subtype.val : s → M),
          (SmoothEmbedding.ofIsSmoothEmbedding _ hi).IsNondegenerateCriticalSubmanifold
              (fun y ↦ μ y ξ) ∧
            ∀ y : s, LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap =
              fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) (y : M) := by
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  obtain ⟨C, hman, hemb, hrange⟩ :=
    exists_isSmoothEmbedding_of_subset_fixedPointsOfFinrank (K := Lie.closedOneParameterSubgroup ξ)
      (fun g ↦ hK g g.property) hL hsd hs
  let := C
  refine ⟨C, hman, hemb, h.isNondegenerateCriticalSubmanifold_of_fixedTangentSubspace_le hσ
    (fun y ↦ ?_) (fun y ↦ ?_), hrange⟩ <;> rw [SmoothEmbedding.coe_ofIsSmoothEmbedding]
  · exact (mem_fixedPointsOfFinrank.1 (hsd y.property)).1
  · exact (hrange y).ge

/-- *The components of a moment map are Morse–Bott.* Suppose that the closure $`T_{\xi}` of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` acts by isometries of a smooth Riemannian metric. For every
subspace {lean}`L` of the model of dimension {lean}`d`, the set $`M^{T_{\xi}}_d` of points fixed by
$`T_{\xi}` whose fixed tangent subspace has dimension {lean}`d` is a smooth manifold modelled on
{lean}`L` whose inclusion into {lean}`M` is a smooth embedding and a nondegenerate critical
submanifold of the component $`\mu^{\xi}`, with tangent image at each point the fixed tangent
subspace of $`T_{\xi}`. These sets cover the critical set of $`\mu^{\xi}`
({name}`criticalPoints_eq_iUnion_fixedPointsOfFinrank`). -/
theorem exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ g ∈ Lie.closedOneParameterSubgroup ξ, ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E') x),
      inner ℝ (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x u) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (g • ·) x w) =
        inner ℝ u w)
    {d : ℕ} {L : Submodule ℝ E'} (hL : Module.finrank ℝ L = d) :
    ∃ C : ChartedSpace L
        (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d), letI := C
      IsManifold 𝓘(ℝ, L) ∞
          (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d) ∧
        ∃ hi : IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E') ∞
          (Subtype.val : fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d →
            M),
          (SmoothEmbedding.ofIsSmoothEmbedding _ hi).IsNondegenerateCriticalSubmanifold
              (fun y ↦ μ y ξ) ∧
            ∀ y : fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d,
              LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap =
                fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) (y : M) :=
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  h.exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank hσ hK hL subset_rfl
    (isOpen_preimage_val_fixedPointsOfFinrank (K := Lie.closedOneParameterSubgroup ξ)
      (fun g ↦ hK g g.property) d)

/-- *Open parts of the critical set of a compact group action are Morse–Bott.* For a compact Lie
group {lean}`G` acting smoothly on a σ-compact manifold with a nondegenerate two-form {lean}`σ` and
moment map {lean}`μ`, let {lean}`s` be a subset of the fixed set $`M^{T_{\xi}}` of the closure
$`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, the critical set of $`\mu^{\xi}`, which is
open in it and at whose points the fixed tangent subspace of $`T_{\xi}` has dimension {lean}`d`. For
every subspace {lean}`L` of the model of dimension {lean}`d`, {lean}`s` is a smooth manifold
modelled on {lean}`L` whose inclusion into {lean}`M` is a smooth embedding and a nondegenerate
critical submanifold of the component $`\mu^{\xi}`, with tangent image at each point the fixed
tangent subspace of $`T_{\xi}`.
-/
theorem exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank_of_compactSpace
    [CompactSpace G] [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate) {s : Set M} {d : ℕ} {L : Submodule ℝ E'}
    (hL : Module.finrank ℝ L = d)
    (hsd : s ⊆ fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d)
    (hs : IsOpen ((↑) ⁻¹' s : Set (MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M))) :
    ∃ C : ChartedSpace L s, letI := C
      IsManifold 𝓘(ℝ, L) ∞ s ∧
        ∃ hi : IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E') ∞ (Subtype.val : s → M),
          (SmoothEmbedding.ofIsSmoothEmbedding _ hi).IsNondegenerateCriticalSubmanifold
              (fun y ↦ μ y ξ) ∧
            ∀ y : s, LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap =
              fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) (y : M) :=
  of_forall_riemannianBundle_inner_mfderiv I G fun hG ↦
    h.exists_isNondegenerateCriticalSubmanifold_of_subset_fixedPointsOfFinrank hσ
      (fun a _ ↦ hG a) hL hsd hs

/-- *The components of the moment map of a compact group action are Morse–Bott.* For a compact Lie
group {lean}`G` acting smoothly on a σ-compact manifold with a nondegenerate two-form {lean}`σ` and
moment map {lean}`μ`, and for every {lean}`ξ` in the Lie algebra and every subspace {lean}`L` of the
model of dimension {lean}`d`, the set $`M^{T_{\xi}}_d` of points fixed by the closure $`T_{\xi}` of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` whose fixed tangent subspace has dimension {lean}`d` is a
smooth manifold modelled on {lean}`L` whose inclusion into {lean}`M` is a smooth embedding and a
nondegenerate critical submanifold of the component $`\mu^{\xi}`, with tangent image at each point
the fixed tangent subspace of $`T_{\xi}`. -/
theorem exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace
    [CompactSpace G] [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate) {d : ℕ} {L : Submodule ℝ E'} (hL : Module.finrank ℝ L = d) :
    ∃ C : ChartedSpace L
        (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d), letI := C
      IsManifold 𝓘(ℝ, L) ∞
          (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d) ∧
        ∃ hi : IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E') ∞
          (Subtype.val : fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d →
            M),
          (SmoothEmbedding.ofIsSmoothEmbedding _ hi).IsNondegenerateCriticalSubmanifold
              (fun y ↦ μ y ξ) ∧
            ∀ y : fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d,
              LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap =
                fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) (y : M) :=
  of_forall_riemannianBundle_inner_mfderiv I G fun hG ↦
    h.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank hσ (fun a _ ↦ hG a) hL

/-- *The components of the moment map of a compact group action are Morse–Bott functions.* For a
compact Lie group {lean}`G` acting smoothly on a σ-compact manifold with a nondegenerate two-form
{lean}`σ` and moment map {lean}`μ`, and for every {lean}`ξ` in the Lie algebra, the component
$`\mu^{\xi}` is a Morse–Bott function: near each critical point a smooth chart flattens the critical
set, the fixed set of the closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`, onto a
linear subspace whose preimage under the derivative of the chart is the kernel of the Hessian of
$`\mu^{\xi}` at each critical point of the chart. -/
theorem isMorseBott [CompactSpace G] [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate) (ξ : GroupLieAlgebra I G) :
    IsMorseBott 𝓘(ℝ, E') fun y ↦ μ y ξ := by
  have : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := ∞) (by simp)
  refine ⟨h.contMDiff ξ, fun x hx ↦ ?_⟩
  -- A critical point lies on one of the Morse–Bott critical submanifolds `M^{T_ξ}_d`.
  obtain ⟨d, hd⟩ := mem_iUnion.1 (h.criticalPoints_eq_iUnion_fixedPointsOfFinrank hσ ξ ▸ hx)
  -- The fixed tangent subspace at `x`, of dimension `d`, is a subspace of the model `E'`, which is
  -- the tangent space `T_x M` by definition.
  let L : Submodule ℝ E' := fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) x
  obtain ⟨C, -, hemb, hcrit, -⟩ :=
    h.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace hσ
      (L := L) (mem_fixedPointsOfFinrank.1 hd).2
  -- The charted-space structure `C` on `M^{T_ξ}_d` is only given by the existential above, so
  -- instance search cannot find it: install it as a local instance.
  let := C
  simpa only [SmoothEmbedding.coe_ofIsSmoothEmbedding] using
    hcrit.exists_sliceChart le_rfl ⟨x, hd⟩

/-- *Orbits of a centralizing subgroup on the critical set are Morse–Bott.* Let a compact Lie group
{lean}`G` act smoothly on a σ-compact manifold with a nondegenerate two-form {lean}`σ` and moment
map {lean}`μ`, let {lean}`ξ` be in the Lie algebra, and let {lean}`Z` be a closed subgroup commuting
with the closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}` and having finitely many
orbits on the critical set of $`\mu^{\xi}`. Let {lean}`p` be a critical point, {lean}`d` the
dimension of the space of tangent vectors at {lean}`p` fixed by $`T_{\xi}`, and {lean}`L` a subspace
of the model of dimension {lean}`d`. Then $`M^{T_{\xi}}_d` is a smooth manifold modelled on
{lean}`L` whose inclusion into {lean}`M` is a smooth embedding, the {lean}`Z`-orbit of {lean}`p` is
an open subset $`U` of $`M^{T_{\xi}}_d`, and the inclusion of $`U` into {lean}`M` is a nondegenerate
critical submanifold of $`\mu^{\xi}`, whose tangent space at each point is the space of tangent
vectors fixed by $`T_{\xi}`. -/
theorem exists_isNondegenerateCriticalSubmanifold_orbit [CompactSpace G] [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate) {Z : Subgroup G} (hZc : IsClosed (Z : Set G))
    (hZ : Z ≤ Subgroup.centralizer (Lie.closedOneParameterSubgroup ξ : Set G))
    (hfin : (MulAction.orbit Z '' criticalPoints 𝓘(ℝ, E') fun y ↦ μ y ξ).Finite) {p : M}
    (hp : p ∈ criticalPoints 𝓘(ℝ, E') fun y ↦ μ y ξ) {d : ℕ}
    (hd : Module.finrank ℝ
      (fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) p) = d)
    {L : Submodule ℝ E'} (hL : Module.finrank ℝ L = d) :
    ∃ (_ : ChartedSpace L
        (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d))
      (_ : IsManifold 𝓘(ℝ, L) ∞
        (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d))
      (hi : IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E') ∞
        (Subtype.val : fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d → M))
      (U : TopologicalSpace.Opens
        (fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d)),
      range (Subtype.val ∘ (Subtype.val : U → _)) = MulAction.orbit Z p ∧
        SmoothEmbedding.IsNondegenerateCriticalSubmanifold
          ((SmoothEmbedding.ofIsSmoothEmbedding _ hi).compLocalDiffeomorph (Subtype.val : U → _)
            isLocalDiffeomorph_subtype_val Topology.IsEmbedding.subtypeVal)
          (fun y ↦ μ y ξ) ∧
        ∀ y : U, LinearMap.range
            (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') (Subtype.val ∘ (Subtype.val : U → _)) y).toLinearMap =
          fixedTangentSubspace 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ)
            ((Subtype.val ∘ (Subtype.val : U → _)) y) := by
  obtain ⟨C, hman, hi, hMB, hrange⟩ :=
    h.exists_isNondegenerateCriticalSubmanifold_fixedPointsOfFinrank_of_compactSpace hσ (ξ := ξ) hL
  let := C
  have := hman
  have hcrit := h.criticalPoints_eq_fixedPoints hσ ξ
  have : ContMDiffConstSMul 𝓘(ℝ, E') ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZc.isCompact
  -- The `Z`-orbits are compact, hence closed, and `Z` preserves `M^{T_ξ}_d`.
  have hclosed (q : M) : IsClosed (MulAction.orbit Z q) :=
    (isCompact_range (continuous_subtypeVal.smul continuous_const)).isClosed
  have hsub : MulAction.orbit Z p ⊆
      fixedPointsOfFinrank 𝓘(ℝ, E') (Lie.closedOneParameterSubgroup ξ) M d := by
    rintro _ ⟨k, rfl⟩
    exact (smul_mem_fixedPointsOfFinrank_iff (n := ∞) (by simp)
      (Subgroup.centralizer_le_normalizer _ (hZ k.property))).2
      (mem_fixedPointsOfFinrank.2 ⟨hcrit ▸ hp, hd⟩)
  -- Finitely many closed `Z`-orbits meet `M^{T_ξ}_d`, so each of them is open in it.
  have hU := (isClopen_preimage_val_orbit_of_finite (hfin.subset <| image_mono <|
    hcrit ▸ fixedPointsOfFinrank_subset_fixedPoints (I := 𝓘(ℝ, E')) d) (fun q _ ↦ hclosed q)
      p).isOpen
  refine ⟨C, hman, hi, ⟨_, hU⟩, ?_, hMB.compLocalDiffeomorph (by simp) _ _, fun y ↦ ?_⟩
  · rw [range_comp, Subtype.range_coe, TopologicalSpace.Opens.coe_mk,
      Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  · rw [Manifold.range_mfderiv_comp_subtype_val, hrange, Function.comp_apply]

end Model

end TauCeti.SmoothTwoForm.IsMomentMap
