/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull.FixedComponent
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.AffineSpan
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Isotropy
import scripts.DocRoles

set_option doc.verso true

/-!
# The walls of a torus moment map

Let a torus $`G`, a compact connected commutative Lie group, act smoothly on a compact boundaryless
manifold $`M` modelled on a finite-dimensional space, preserving a nondegenerate two-form $`\sigma`,
with moment map $`\mu : M \to \mathfrak{g}^*`. Write $`\mathfrak{k} = \{\xi \mid \xi_M = 0\}` for
the kernel of the infinitesimal action, which lies in every isotropy algebra
$`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}`. The differential $`d\mu_x` has range the annihilator
of $`\mathfrak{g}_x`, while for connected $`M` the image $`\mu(M)` affinely spans a translate of the
annihilator of $`\mathfrak{k}` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.vectorSpan_range`). We call
$`x` a _critical point_ of $`\mu` when $`\mathfrak{g}_x \ne \mathfrak{k}`, and its image a _critical
value_. For an effective action, $`\mathfrak{k} = 0`, and the critical points are the points with
nontrivial isotropy algebra, exactly the points at which $`d\mu_x` is not surjective
({name}`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`).

This file proves that the critical values lie on finitely many _walls_, convex polytopes of
smaller dimension than the moment image:

*if $`\mathfrak{g}_x \ne \mathfrak{k}`, then $`\mu(x)` lies in the convex hull of a set $`s` of
values of $`\mu` at fixed points of $`G` whose affine span is strictly smaller than that of
$`\mu(M)`*

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt`).
Since $`\mu` takes finitely many values on the fixed-point set
({name}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`), there are finitely many such
sets $`s`, so the critical values lie in a finite union of convex hulls of smaller dimension
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.image_setOf_isotropy_ne_subset_biUnion_convexHull`).

The proof is Atiyah's argument, the one used for the critical values of the norm square
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.CriticalValue")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_isMinOn_convexHull`).
Choose $`\beta \in \mathfrak{g}_x` outside $`\mathfrak{k}`. Then $`x` is fixed by the closure
$`T_{\beta}` of the one-parameter subgroup of $`\beta`, and with $`Z` the connected component of the
fixed set of $`T_{\beta}` through $`x`, $`\mu(x)` lies in the convex hull of $`s = \mu(Z \cap M^G)`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`).
The component $`\mu^{\beta} = \langle\mu, \beta\rangle` is constant on $`Z`, so $`s` lies in the
affine hyperplane $`\{\nu \mid \langle\nu, \beta\rangle = \langle\mu(x), \beta\rangle\}`. It does
not contain $`\mu(M)`: otherwise $`\mu^{\beta}` would be constant on $`M`, and then $`\beta_M = 0`
by nondegeneracy, that is, $`\beta \in \mathfrak{k}`.

Consequences for the moment map read in the continuous dual $`\mathfrak{g}^*`:

* the critical set is closed when $`\sigma` is symplectic, since isotropy algebras can only shrink
  near a point ({name}`TauCeti.SmoothTwoForm.IsMomentMap.eventually_isotropy_le`), so the set of
  critical values is compact
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isCompact_image_setOf_isotropy_ne`);
* for an effective action on a connected manifold, each wall lies in a proper affine subspace of
  $`\mathfrak{g}^*`, so the critical values form a null set for every additive Haar measure on
  $`\mathfrak{g}^*`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.addHaar_image_setOf_isotropy_ne_bot`), and the
  regular values are dense in $`\mathfrak{g}^*`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.dense_compl_image_setOf_isotropy_ne_bot`); when
  $`\sigma` is symplectic they form a dense open subset;
* the Duistermaat–Heckman measure gives the critical values measure zero
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot`).

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt)}`exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt`:
  a critical value is in the convex hull of a set of fixed-point values spanning an affine subspace
  smaller than that of $`\mu(M)`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.image_setOf_isotropy_ne_subset_biUnion_convexHull)}`image_setOf_isotropy_ne_subset_biUnion_convexHull`:
  the critical values lie in the union of the walls.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isCompact_image_setOf_isotropy_ne)}`isCompact_image_setOf_isotropy_ne`:
  the set of critical values is compact.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.addHaar_image_setOf_isotropy_ne_bot)}`addHaar_image_setOf_isotropy_ne_bot`:
  for an effective action the critical values are null.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.dense_compl_image_setOf_isotropy_ne_bot)}`dense_compl_image_setOf_isotropy_ne_bot`:
  for an effective action the regular values are dense.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot)}`duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot`:
  the Duistermaat–Heckman measure of the critical values is zero.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsMulCommutative G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped IsMulCommutative in
/-- *The set of critical values of a torus moment map is compact.* Let a compact commutative Lie
group act smoothly on a compact boundaryless symplectic manifold $`(M, \sigma)`, preserving
{lean}`σ`, with moment map {lean}`μ`. Then the values of {lean}`μ`, read in the continuous dual
$`\mathfrak{g}^*`, at the points whose isotropy algebra is not the kernel $`\mathfrak{k}` of the
infinitesimal action form a compact set. -/
theorem isCompact_image_setOf_isotropy_ne [I.Boundaryless]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    IsCompact ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
        LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap}) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set a := InfinitesimalAction.fundamental I G I' M
  -- These points form a closed set: near `x`, `𝔨 ≤ 𝔤_y ≤ 𝔤_x`.
  refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_))
    |>.image h.contMDiff_toContinuousLinearMap.continuous
  filter_upwards [h.eventually_isotropy_le hσ hσG x] with y hy
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx ⊢
  exact le_antisymm (hx ▸ (LieSubalgebra.toSubmodule_le_toSubmodule _ _).2 hy)
    (a.ker_toLinearMap_le_isotropy y)

variable [PreconnectedSpace G]

/-- *Critical values of a torus moment map lie on walls.* Let a compact connected commutative Lie
group {lean}`G` act smoothly on a compact boundaryless manifold, preserving a nondegenerate two-form
{lean}`σ`, with moment map {lean}`μ`. If the isotropy algebra $`\mathfrak{g}_x` of {lean}`x` is not
the kernel $`\mathfrak{k}` of the infinitesimal action, then $`\mu(x)` lies in the convex hull of a
set $`s` of values of {lean}`μ` at fixed points of {lean}`G` whose affine span is strictly contained
in the affine span of $`\mu(M)`. -/
theorem exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    (hx : ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
      LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap) :
    ∃ s ⊆ μ '' MulAction.fixedPoints G M,
      μ x ∈ convexHull ℝ s ∧ affineSpan ℝ s < affineSpan ℝ (range μ) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set a := InfinitesimalAction.fundamental I G I' M
  -- Some `β ∈ 𝔤_x` does not lie in `𝔨`.
  obtain ⟨β, hβx, hβ⟩ : ∃ β ∈ (a.isotropy x).toSubmodule, β ∉ LinearMap.ker a.toLinearMap := by
    by_contra! hle
    exact hx (le_antisymm hle (a.ker_toLinearMap_le_isotropy x))
  -- `x` is fixed by the closure `T_β` of the one-parameter subgroup of `β`.
  have hxβ : x ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M := fun g ↦
    Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le.1 hβx g.property
  -- Atiyah's argument gives fixed-point values `s` in the hyperplane `⟨ν, β⟩ = ⟨μ x, β⟩` whose
  -- convex hull contains `μ x`.
  obtain ⟨s, hs, hxs, hsβ⟩ := h.exists_subset_image_fixedPoints_mem_convexHull_apply_eq hσ hσG hxβ
  refine ⟨s, hs, hxs, lt_of_le_of_ne (affineSpan_mono ℝ (hs.trans (image_subset_range _ _)))
    fun heq ↦ hβ ?_⟩
  set P : AffineSubspace ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    AffineSubspace.mk' (μ x) (LinearMap.ker (Module.Dual.eval ℝ _ β))
  have hmemP {ν : Module.Dual ℝ (GroupLieAlgebra I G)} : ν ∈ P ↔ ν β = μ x β := by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, Module.Dual.eval_apply, vsub_eq_sub,
      LinearMap.sub_apply, sub_eq_zero]
  have hP : affineSpan ℝ s ≤ P := affineSpan_le.2 fun ν hν ↦ hmemP.2 (hsβ ν hν)
  -- If the hyperplane contained `μ(M)`, `μ^β` would be constant, so `β_M = 0`.
  have hconst (y : M) : μ y β = μ x β :=
    hmemP.1 (hP (heq ▸ mem_affineSpan ℝ (mem_range_self y)))
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap]
  exact h.eq_zero_of_forall_apply_eq hσ fun y y' ↦ (hconst y).trans (hconst y').symm

/-- *The critical values of a torus moment map lie in the union of the walls.* Let a compact
connected commutative Lie group act smoothly on a compact boundaryless manifold, preserving a
nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`. The values of {lean}`μ` at the points
whose isotropy algebra is not the kernel $`\mathfrak{k}` of the infinitesimal action lie in the
union of the convex hulls of the sets of values of {lean}`μ` at fixed points whose affine span is
strictly contained in that of $`\mu(M)`. There are finitely many such sets, since {lean}`μ` takes
finitely many values at fixed points
({name}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`). -/
theorem image_setOf_isotropy_ne_subset_biUnion_convexHull
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    μ '' {x | ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
        LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap} ⊆
      ⋃ s ∈ {s | s ⊆ μ '' MulAction.fixedPoints G M ∧
        affineSpan ℝ s < affineSpan ℝ (range μ)}, convexHull ℝ s := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hxs, hlt⟩ :=
    h.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt hσ hσG hx
  exact mem_biUnion ⟨hs, hlt⟩ hxs

section Effective

variable [PreconnectedSpace M] [FaithfulSMul G M]

omit [IsMulCommutative G] [CompactSpace G] [CompactSpace M] [PreconnectedSpace G] in
/-- For an effective action on a connected manifold, a wall carried by a linear equivalence
$`e : \mathfrak{g}^* \simeq V`, such as the identification of $`\mathfrak{g}^*` with the continuous
dual, lies in a proper affine subspace: its preimage spans an affine subspace strictly smaller than
the affine span $`\mathfrak{g}^*` of $`\mu(M)`. -/
private theorem affineSpan_image_linearEquiv_ne_top
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] V)
    {s : Set (Module.Dual ℝ (GroupLieAlgebra I G))} (hs : affineSpan ℝ s < affineSpan ℝ (range μ)) :
    affineSpan ℝ (e '' s) ≠ ⊤ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  intro htop
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [range_eq_empty, AffineSubspace.span_empty] at hs
    exact not_lt_bot hs
  -- `e` is a linear equivalence, so `s` would span all of `𝔤^*`, which is the span of `μ(M)`.
  rw [← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.span_eq_top_iff] at htop
  exact hs.ne (htop.trans (h.affineSpan_range_eq_top_of_faithfulSMul hσ).symm)

/-- *The critical values of an effective torus moment map are null.* Let a compact connected
commutative Lie group {lean}`G` act smoothly and effectively on a compact connected boundaryless
manifold, preserving a nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`. Then the values
of {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, at the points with nontrivial isotropy
algebra form a null set for every additive Haar measure on $`\mathfrak{g}^*`. -/
theorem addHaar_image_setOf_isotropy_ne_bot [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Measure (StrongDual ℝ E)) [ν.IsAddHaarMeasure] :
    ν ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥}) = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `LinearMap.toContinuousLinearMap`, as a linear equivalence out of `𝔤*`.
  let e : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E)
  -- Each wall `conv s` is carried into the proper affine subspace spanned by `e '' s`.
  set S := {s | s ⊆ μ '' MulAction.fixedPoints G M ∧ affineSpan ℝ s < affineSpan ℝ (range μ)}
  have hS : S.Countable :=
    (h.finite_image_fixedPoints.finite_subsets.subset fun (s : Set _) (hs : s ∈ S) ↦ hs.1).countable
  refine measure_mono_null (t := ⋃ s ∈ S, (affineSpan ℝ (e '' s) : Set (StrongDual ℝ E))) ?_
    ((measure_biUnion_null_iff hS).2 fun s hs ↦ Measure.addHaar_affineSubspace ν _
      (affineSpan_image_linearEquiv_ne_top h hσ e hs.2))
  rintro _ ⟨x, hx, rfl⟩
  -- For an effective action `𝔨 = 0`, so `x` is a critical point.
  have hx' : ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≠
      LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap := by
    rwa [InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, ne_eq,
      LieSubalgebra.toSubmodule_eq_bot]
  obtain ⟨s, hs, hxs, hlt⟩ :=
    h.exists_subset_image_fixedPoints_mem_convexHull_affineSpan_lt hσ hσG hx'
  refine mem_biUnion (x := s) ⟨hs, hlt⟩ (convexHull_subset_affineSpan _ ?_)
  -- The value of `μ` at `x`, read in `𝔤*`, is `e (μ x)` by definition of `e`.
  change e (μ x) ∈ convexHull ℝ (e '' s)
  rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.image_convexHull]
  exact mem_image_of_mem _ hxs

/-- *The regular values of an effective torus moment map are dense.* Let a compact connected
commutative Lie group {lean}`G` act smoothly and effectively on a compact connected boundaryless
manifold, preserving a nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`. Then the
complement of the set of values of {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, at the
points with nontrivial isotropy algebra is dense in $`\mathfrak{g}^*`. -/
theorem dense_compl_image_setOf_isotropy_ne_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Dense ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
      {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥})ᶜ := by
  borelize (StrongDual ℝ E)
  -- A null set for a Haar measure has empty interior.
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null
    (h.addHaar_image_setOf_isotropy_ne_bot hσ hσG Measure.addHaar))

/-- *The Duistermaat–Heckman measure of the critical values is zero.* Let a compact connected
commutative Lie group {lean}`G` act smoothly and effectively on a compact connected boundaryless
manifold {lean}`M` of dimension {lean}`2 * n`, preserving a nondegenerate two-form {lean}`σ`, with
moment map {lean}`μ`. Then the Duistermaat–Heckman measure $`\mu_* |\sigma^n / n!|`, with {lean}`μ`
read in the continuous dual $`\mathfrak{g}^*`, gives measure zero to the values of {lean}`μ` at the
points with nontrivial isotropy algebra. -/
theorem duistermaatHeckmanMeasure_image_setOf_isotropy_ne_bot [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} [Fact (Module.finrank ℝ E' = 2 * n)]
    [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    σ.duistermaatHeckmanMeasure n
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
        ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ''
          {x | (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥}) = 0 :=
  h.duistermaatHeckmanMeasure_absolutelyContinuous hσ Measure.addHaar
    (h.addHaar_image_setOf_isotropy_ne_bot hσ hσG Measure.addHaar)

end Effective

end TauCeti.SmoothTwoForm.IsMomentMap
