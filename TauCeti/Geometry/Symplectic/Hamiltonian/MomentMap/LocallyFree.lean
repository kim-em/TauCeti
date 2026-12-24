/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
public import TauCeti.Geometry.Manifold.Submersion.ConvexChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Convexity charts of moment maps at locally free points

Let a Lie group $`G` act smoothly on a finite-dimensional boundaryless manifold $`M` with a two-form
$`\sigma`, with moment map $`\mu : M \to \mathfrak{g}^*`. Read in the continuous dual
$`\mathfrak{g}^*`, $`\mu` is a smooth map whose differential at $`x` is the moment-map differential
$`d\mu_x`, $`\langle d\mu_x(v), \xi \rangle = \sigma(\xi_M(x), v)`. Where $`\sigma` is
nondegenerate, $`d\mu_x` is surjective exactly when the isotropy algebra $`\mathfrak{g}_x` is
trivial, that is, when the action is locally free at $`x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`). At such a point $`\mu` is a
submersion, so the submersion normal form gives arbitrarily small convexity charts of $`\mu` around
$`x` ({name}`ContMDiffOn.exists_isConvexChart_subset_of_surjective_mfderiv`).

At a fixed point of a compact commutative Lie group, the weight normal form gives convexity charts
too ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart_subset`). These are the two
extreme cases of the convexity charts of a moment map of a compact commutative Lie group at an
arbitrary point, built from the local normal form at points with nontrivial stabilizers
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`,
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity`), from which the
convexity theorem for such moment maps follows.

For a circle, a compact connected commutative Lie group of dimension one, there are no other points:
its isotropy algebras are $`0` or all of $`\mathfrak{g}`, and a point whose isotropy algebra is
$`\mathfrak{g}` is a critical point of every component of $`\mu`, hence fixed
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one`).

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.contMDiff_toContinuousLinearMap)}`contMDiff_toContinuousLinearMap`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_toContinuousLinearMap_apply)}`mfderiv_toContinuousLinearMap_apply`:
  a moment map read in the continuous dual is smooth, with differential $`d\mu_x`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff)}`surjective_mfderiv_toContinuousLinearMap_iff`:
  where $`\sigma` is nondegenerate, a moment map is a submersion exactly at the locally free points.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart_subset_of_isotropy_eq_bot)}`exists_isConvexChart_subset_of_isotropy_eq_bot`:
  a moment map has arbitrarily small convexity charts around every point where the action is locally
  free and $`\sigma` is nondegenerate.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one)}`mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one`:
  a circle action is locally free off its fixed points.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (connectedness of the fibres of the moment map of a circle action).
* J. Hilgert, K.-H. Neeb and W. Plank, _Symplectic convexity theorems and coadjoint orbits_,
  Compositio Math. 94 (1994), 129–180, Sections 3–4 (local convexity data of moment maps).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 27.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Regular points of a moment map -/

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- A moment map, read in the continuous dual $`\mathfrak{g}^*`, is smooth. -/
theorem contMDiff_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) :
    ContMDiff I' 𝓘(ℝ, StrongDual ℝ E) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
  -- The evaluations of `LinearMap.toContinuousLinearMap (μ x)` are the components `μ_ξ`.
  fun _ ↦ contMDiffAt_clm_apply.2 fun ξ ↦ (h.contMDiff ξ).contMDiffAt

/-- The differential of a moment map, read in the continuous dual $`\mathfrak{g}^*`, is the
moment-map differential $`d\mu_x`. -/
theorem mfderiv_toContinuousLinearMap_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (x : M)
    (v : TangentSpace I' x) :
    mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x v =
      LinearMap.toContinuousLinearMap (h.differential x v) := by
  have hf := (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp) : MDifferentiableAt _ _
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  -- Evaluation at `ξ` is continuous linear, so it commutes with the differential.
  have hcomp : (fun y ↦ μ y ξ) =
      ContinuousLinearMap.apply ℝ ℝ ξ ∘
        fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) := by
    ext y
    -- `μ y` lives in `Module.Dual ℝ (GroupLieAlgebra I G)`, not syntactically `E →ₗ[ℝ] ℝ`, so
    -- `simp` cannot use `LinearMap.coe_toContinuousLinearMap'`; we apply it directly.
    exact (congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ).symm
  have h' := mfderiv_comp_apply x (ContinuousLinearMap.apply ℝ ℝ ξ).mdifferentiableAt hf v
  rw [← hcomp, (ContinuousLinearMap.apply ℝ ℝ ξ).mfderiv_eq] at h'
  -- Both sides are `dμ_ξ (v)`.
  exact h'.symm.trans
    (((mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply (fun y ↦ μ y ξ) x v).trans
      (NormedSpace.fromTangentSpace_symm_apply _ _)).trans
    ((h.differential_apply x v ξ).symm.trans
      (congrFun (LinearMap.coe_toContinuousLinearMap' (h.differential x v)) ξ).symm))

end Regular

section RegularChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I'.Boundaryless] in
/-- *A moment map is a submersion exactly at the locally free points.* At a point {lean}`x` where
{lean}`σ` is nondegenerate, the differential of a moment map, read in the continuous dual
$`\mathfrak{g}^*`, is surjective exactly when the isotropy algebra $`\mathfrak{g}_x` is trivial. -/
theorem surjective_mfderiv_toContinuousLinearMap_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) :
    Surjective (mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  rw [← h.differential_surjective_iff hσ]
  -- Read in `𝔤*`, the differential is `dμ_x` followed by the linear equivalence `𝔤^* ≃ 𝔤*`.
  let T : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  have hd : ⇑(mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) =
      T ∘ h.differential x :=
    funext (h.mfderiv_toContinuousLinearMap_apply x)
  rw [hd]
  exact EquivLike.comp_surjective _ T

/-- *Convexity charts at locally free points.* Let a Lie group {lean}`G` act smoothly on a
finite-dimensional boundaryless manifold {lean}`M` with a two-form {lean}`σ`, with moment map
{lean}`μ`. At a point {lean}`x` where {lean}`σ` is nondegenerate and the isotropy algebra
$`\mathfrak{g}_x` is trivial, {lean}`μ` is a submersion, and every neighbourhood of {lean}`x`
contains a convexity chart of {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, containing
{lean}`x`. -/
theorem exists_isConvexChart_subset_of_isotropy_eq_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate)
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U ⊆ N, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U :=
  h.contMDiff_toContinuousLinearMap.contMDiffOn
    |>.exists_isConvexChart_subset_of_surjective_mfderiv isOpen_univ (mem_univ x) (by simp)
      ((h.surjective_mfderiv_toContinuousLinearMap_iff hσ).2 hx) hN

end RegularChart

/-! ### Circle actions are locally free off their fixed points -/

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *A circle action is locally free off its fixed points.* Let a compact connected commutative Lie
group {lean}`G` of dimension one act smoothly on a boundaryless manifold {lean}`M` with a
nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`. Then every point of {lean}`M` is fixed
by {lean}`G` or has trivial isotropy algebra. -/
theorem mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hE : Module.finrank ℝ E = 1) (x : M) :
    x ∈ MulAction.fixedPoints G M ∨ (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  refine or_iff_not_imp_right.2 fun hx ↦ ?_
  -- A nonzero subspace of the line `𝔤` is all of `𝔤`.
  have htop : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊤ := by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    -- `GroupLieAlgebra I G` is the tangent space at `1`, which is the model space `E` by
    -- definition, so `hE` is its dimension.
    rw [show Module.finrank ℝ (GroupLieAlgebra I G) = 1 from hE, Nat.one_le_iff_ne_zero,
      Ne, Submodule.finrank_eq_zero, LieSubalgebra.toSubmodule_eq_bot]
    exact hx
  -- So `x` is critical for every component, in particular for a generic one, whose critical
  -- set is the fixed-point set.
  obtain ⟨ξ, hξ⟩ := (dense_setOf_criticalPoints_eq_fixedPoints G h hσ).nonempty
  rw [← mem_ofPred_eq.mp hξ, h.mem_criticalPoints_iff_mem_isotropy (hσ.nondegenerate_bilinFormAt x),
    htop]
  exact LieSubalgebra.mem_top ξ

end Circle

end TauCeti.SmoothTwoForm.IsMomentMap
