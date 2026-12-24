/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.GradientFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Critical
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm-square stratification of a torus moment map

Let a compact commutative Lie group $`G`, such as a torus, act smoothly on a compact
finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*`. Let $`T : \mathfrak{g}^* \to V` be an injective linear map
into a real inner product space, for instance an isometry for an inner product on $`\mathfrak{g}^*`,
put $`f = \|T \circ \mu\|^2`, and equip $`M` with a $`C^1` Riemannian metric. This file assembles
*Kirwan's stratification* of $`M` by the negative gradient flow of $`f`.

The strata are indexed by the values $`\nu = \mu(p) \in \mathfrak{g}^*` of the moment map at
critical points $`p` of $`f`, which form a finite set $`B`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_norm_apply_sq`, proved in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Critical` and deduced from
Kirwan's finiteness theorem
{name}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq` for the symmetric
positive definite $`K : \mathfrak{g}^* \to \mathfrak{g}` with
$`\langle \nu', K \nu \rangle = \langle\langle T \nu', T \nu \rangle\rangle`). The critical set of
index $`\nu` is $`C_{\nu} = \mu^{-1}(\nu) \cap \operatorname{Crit}(f)`, a compact set on which
$`f = \|T \nu\|^2`, and its stratum $`S_{\nu}` is its stable set for the negative gradient flow of
$`f` ({name}`TauCeti.negGradientStableSet`), the set of points whose trajectory converges into
$`C_{\nu}`.

* The strata partition $`M`: every point lies in exactly one stratum
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_mem_negGradientStableSet`), and the
  strata with index in the finite set $`B` cover $`M`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.biUnion_negGradientStableSet_eq_univ`), since every
  trajectory converges to a critical point
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_tendsto_maximalIntegralCurve_neg_mgradient`).
* The closure of a stratum lies in the union of the strata of no smaller norm:
  $`\operatorname{closure}(S_{\nu}) \subseteq \bigcup \{S_{\nu'} \mid \nu' \in B, \|T \nu\| \le \|T \nu'\|\}`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.closure_negGradientStableSet_subset`). Indeed $`f`
  decreases along trajectories, so it stays at least $`\|T \nu\|^2` along trajectories starting in
  $`S_{\nu}`, and by continuity of the flow also along those starting in its closure
  ({name}`TauCeti.le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet`).
* Consequently, for every $`c`, the union of the strata with $`\|T \nu\| \le c` is open
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_biUnion_negGradientStableSet`): its complement
  is a finite union of strata, closed under taking closures. For $`c = 0` this is the *openness of
  the semistable set*, the stable set of the zero level $`\mu^{-1}(0)`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_negGradientStableSet_preimage_zero`).

Each stratum strong deformation retracts onto its critical set, by
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_strong_deformation_retraction_negGradientStableSet`
applied to the compact set $`C_{\nu}` on which $`f` is constant.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mem_criticalPoints_mem_negGradientStableSet)}`exists_mem_criticalPoints_mem_negGradientStableSet`:
  every point lies in the stratum of the value of $`\mu` at the limit of its trajectory.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_mem_negGradientStableSet)}`existsUnique_mem_negGradientStableSet`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.biUnion_negGradientStableSet_eq_univ)}`biUnion_negGradientStableSet_eq_univ`:
  the strata partition $`M`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.closure_negGradientStableSet_subset)}`closure_negGradientStableSet_subset`:
  the closure of a stratum lies in the union of the strata of no smaller norm.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isOpen_biUnion_negGradientStableSet)}`isOpen_biUnion_negGradientStableSet`:
  the union of the strata of norm at most $`c` is open.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isOpen_negGradientStableSet_preimage_zero)}`isOpen_negGradientStableSet_preimage_zero`:
  the semistable stratum is open.

## References

* F. C. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical Notes
  31, Princeton University Press, 1984, Sections 3–5 (the indexing set, the strata $`S_{\beta}` and
  their closures).
* E. Lerman, _Gradient flow of the norm squared of a moment map_, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow and the strata as stable sets).
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V)
include h hσ hG

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

/-- *Every point lies in the stratum of the limit of its trajectory.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the trajectory of
$`-\operatorname{grad}(f)` through {lean}`x`, for $`f = \|T \circ \mu\|^2`, converges to a critical
point $`p` of $`f`, and {lean}`x` lies in the stratum of $`\mu p`: the stable set of
$`\mu^{-1}(\mu p) \cap \operatorname{Crit}(f)`. -/
theorem exists_mem_criticalPoints_mem_negGradientStableSet (x : M) :
    ∃ p ∈ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2),
      x ∈ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {μ p} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) ∧
      Tendsto (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x) atTop (𝓝 p) := by
  obtain ⟨p, hp, hxp⟩ := h.exists_tendsto_maximalIntegralCurve_neg_mgradient hσ hG T x
  exact ⟨p, hp,
    mem_negGradientStableSet_of_tendsto ⟨mem_preimage.2 (mem_singleton _), hp⟩ hp hxp, hxp⟩

/-- *The strata of the norm square of a torus moment map partition the manifold.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, every point lies in the stratum of
exactly one $`\nu \in \mathfrak{g}^*`: the stable set, for the negative gradient flow of
$`f = \|T \circ \mu\|^2`, of the critical set $`\mu^{-1}(\nu) \cap \operatorname{Crit}(f)`. -/
theorem existsUnique_mem_negGradientStableSet (x : M) :
    ∃! ν, x ∈ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
      (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) := by
  obtain ⟨p, -, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  refine ⟨μ p, hx, fun ν hν ↦ ?_⟩
  by_contra hne
  refine Set.disjoint_left.1 (disjoint_negGradientStableSet ?_) hν hx
  exact Set.disjoint_left.2 fun y hy hy' ↦
    hne ((mem_singleton_iff.1 (mem_preimage.1 hy.1)).symm.trans (mem_preimage.1 hy'.1))

/-- *The strata of the norm square of a torus moment map cover the manifold.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the strata whose index $`\nu` is a value
of {lean}`μ` at a critical point of $`f = \|T \circ \mu\|^2` cover {lean}`M`. When {lean}`T` is
injective, these indices form a finite set ({name}`finite_image_criticalPoints_norm_apply_sq`). -/
theorem biUnion_negGradientStableSet_eq_univ :
    ⋃ ν ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2),
      negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, hp, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  exact mem_biUnion (mem_image_of_mem μ hp) hx

/-- *The closure of a stratum of the norm square of a torus moment map.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the closure of the stratum of {lean}`ν`,
the stable set of $`\mu^{-1}(\nu) \cap \operatorname{Crit}(f)` for $`f = \|T \circ \mu\|^2`, lies in
the union of the strata whose index $`\nu'` is a value of {lean}`μ` on $`\operatorname{Crit}(f)`
with $`\|T \nu\| \le \|T \nu'\|`. -/
theorem closure_negGradientStableSet_subset (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    closure (negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))) ⊆
      ⋃ ν' ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2), ⋃ (_ : ‖T ν‖ ≤ ‖T ν'‖),
        negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
          (μ ⁻¹' {ν'} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) := by
  intro x hx
  obtain ⟨p, hp, hxS, hxp⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  have hxI := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hxp
  -- Along the trajectory through `x`, `f` stays at least its value `‖T ν‖²` on `μ⁻¹(ν)`.
  have hle : ‖T ν‖ ^ 2 ≤ ‖T (μ p)‖ ^ 2 :=
    le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet
      (h.contMDiff_two_norm_apply_sq T)
      (fun q hq ↦ by rw [mem_singleton_iff.1 (mem_preimage.1 hq.1)]) hx hxI hxp.mapClusterPt
  refine mem_biUnion (mem_image_of_mem μ hp) (mem_iUnion.2 ⟨?_, hxS⟩)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- *The union of the strata of bounded norm is open.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let {lean}`T` be injective. For every
{lean}`c`, the union of the strata of the indices $`\nu \in \mu(\operatorname{Crit}(f))` with
$`\|T \nu\| \le c`, for $`f = \|T \circ \mu\|^2`, is open: its complement is the finite union of the
strata of norm greater than {lean}`c`, which contains the closures of these strata
({name}`closure_negGradientStableSet_subset`). -/
theorem isOpen_biUnion_negGradientStableSet [T2Space G] (hT : Injective T) (c : ℝ) :
    IsOpen (⋃ ν ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2), ⋃ (_ : ‖T ν‖ ≤ c),
      negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))) := by
  set B := μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)
  set S : Module.Dual ℝ (GroupLieAlgebra I G) → Set M := fun ν ↦
    negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
      (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))
  -- The complement of the union is the union of the strata of norm greater than `c`.
  have hcompl : (⋃ ν ∈ B, ⋃ (_ : ‖T ν‖ ≤ c), S ν)ᶜ = ⋃ ν ∈ {ν ∈ B | c < ‖T ν‖}, S ν := by
    ext x
    obtain ⟨ν₀, hx₀, huniq⟩ := h.existsUnique_mem_negGradientStableSet hσ hG T x
    have hν₀ : ν₀ ∈ B := by
      obtain ⟨-, p, hp, -⟩ := mem_negGradientStableSet.1 hx₀
      exact ⟨p, hp.2, mem_singleton_iff.1 (mem_preimage.1 hp.1)⟩
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_sep_iff, not_exists, not_and]
    refine ⟨fun hx ↦ ⟨ν₀, ⟨hν₀, lt_of_not_ge fun hle ↦ hx ν₀ hν₀ hle hx₀⟩, hx₀⟩, ?_⟩
    rintro ⟨ν, ⟨-, hν⟩, hx⟩ ν' - hν' hx'
    obtain rfl := (huniq ν hx).trans (huniq ν' hx').symm
    exact hν.not_ge hν'
  rw [← isClosed_compl_iff, hcompl, ← closure_subset_iff_isClosed,
    ((h.finite_image_criticalPoints_norm_apply_sq hσ hG T hT).subset
      (sep_subset _ _)).closure_biUnion]
  refine iUnion₂_subset fun ν hν ↦ (h.closure_negGradientStableSet_subset hσ hG T ν).trans ?_
  exact iUnion₂_subset fun ν' hν' ↦ iUnion_subset fun hle ↦
    subset_biUnion_of_mem (u := S) ⟨hν', hν.2.trans_le hle⟩

/-- *The semistable stratum is open.* In the setting of
{name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let {lean}`T` be injective. The set of
points whose trajectory of $`-\operatorname{grad}(f)`, for $`f = \|T \circ \mu\|^2`, converges into
the zero level $`\mu^{-1}(0)` is open. -/
theorem isOpen_negGradientStableSet_preimage_zero [T2Space G] (hT : Injective T) :
    IsOpen (negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) (μ ⁻¹' {0})) := by
  -- The zero level consists of minima of `f`, hence of critical points.
  have hzero : μ ⁻¹' {0} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2) = μ ⁻¹' {0} := by
    refine inter_eq_left.2 fun p hp ↦ IsMinOn.mem_criticalPoints
      (isMinOn_univ_iff.2 fun y ↦ ?_) BoundarylessManifold.isInteriorPoint
    rw [mem_singleton_iff.1 (mem_preimage.1 hp), map_zero, norm_zero]
    gcongr
    exact norm_nonneg _
  convert h.isOpen_biUnion_negGradientStableSet hσ hG T hT 0 using 1
  ext x
  simp only [mem_iUnion, exists_prop, norm_le_zero_iff, map_eq_zero_iff T hT]
  constructor
  · intro hx
    obtain ⟨-, p, hp, -⟩ := mem_negGradientStableSet.1 hx
    rw [← hzero] at hp hx
    have hp0 : μ p = 0 := mem_singleton_iff.1 (mem_preimage.1 hp.1)
    exact ⟨μ p, mem_image_of_mem μ hp.2, hp0, hp0 ▸ hx⟩
  · rintro ⟨ν, -, rfl, hx⟩
    rwa [← hzero]

end TauCeti.SmoothTwoForm.IsMomentMap
