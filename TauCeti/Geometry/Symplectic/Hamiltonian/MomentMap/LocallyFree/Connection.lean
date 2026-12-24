/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Connection forms on regular levels of moment maps

Let a compact Lie group $`G` act smoothly on a σ-compact Hausdorff manifold $`M` with a two-form
$`\sigma` and a moment map $`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields. Where
$`\sigma` is nondegenerate, a regular point of $`\mu` is exactly a point with trivial isotropy
algebra ({name}`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`). So
$`G` acts locally freely, but possibly not freely, on a level $`L = \mu^{-1}(c)` of regular points
at which $`\sigma` is nondegenerate, and the connection forms of locally free actions
({name}`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`) apply:
$`L` carries a $`\mathfrak{g}`-valued one-form $`A` with $`A(\xi_L) = -\xi` and
$`(g \cdot -)^* A = \operatorname{Ad}(g) \circ A`. This is a connection form for the principal right
action $`z \cdot g = g^{-1} \cdot z` in the convention $`A(\xi^{\mathrm{right}}) = \xi`, the
connection form of a $`G`-invariant metric
({name}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`). Such forms enter the
Duistermaat–Heckman variation for locally free reduction.

## Main results

The result is in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg)}`exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`:
  a level of regular values on which $`\sigma` is nondegenerate carries a connection form for the
  locally free action.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *Regular levels carry connection forms.* Let a compact Lie group {lean}`G` act smoothly on a
σ-compact Hausdorff manifold {lean}`M` with moment map {lean}`μ` for a two-form {lean}`σ`, and let
the level $`L = \mu^{-1}(c)` carry a manifold structure for which its inclusion is an equivariant
smooth embedding. If every point of $`L` is a regular point of {lean}`μ` at which {lean}`σ` is
nondegenerate, then {lean}`G` acts on $`L` with trivial isotropy algebras, and $`L` carries a
$`\mathfrak{g}`-valued one-form $`A` with $`(g \cdot -)^* A = \operatorname{Ad}(g) \circ A` for
every $`g \in G` and $`A(\xi_L) = -\xi` for every $`\xi \in \mathfrak{g}`. -/
theorem exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} [ChartedSpace H' {x : M // μ x = c}]
    [IsManifold I' ∞ {x : M // μ x = c}] [MulAction G {x : M // μ x = c}]
    [ContMDiffSMul I I' ∞ G {x : M // μ x = c}]
    (hL : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c} → M))
    (hG : ∀ (g : G) (z : {x : M // μ x = c}), ((g • z : {x : M // μ x = c}) : M) = g • (z : M))
    (hreg : ∀ z : {x : M // μ x = c}, IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) z)
    (hσ : ∀ z : {x : M // μ x = c}, (σ.bilinFormAt z).Nondegenerate) :
    ∃ A : SmoothForm I' {x : M // μ x = c} E 1,
      (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c} ↦ g • z)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) ∧
      ∀ (z : {x : M // μ x = c}) (ξ : GroupLieAlgebra I G),
        A.val z ![fundamentalVectorField I' ξ z] = -ξ := by
  -- The level is closed, hence σ-compact.
  have : SigmaCompactSpace {x : M // μ x = c} := (h.isClosed_preimage_singleton c).sigmaCompactSpace
  -- The isotropy algebras of the level lie in those of `M`, which vanish at regular points.
  refine TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    fun z ↦ eq_bot_iff.2 ?_
  rw [← (h.surjective_mfderiv_toContinuousLinearMap_iff (hσ z)).1 (isRegularPoint_iff.1 (hreg z))]
  exact isotropy_fundamental_le_of_map_smul
    (hL.contMDiff.mdifferentiableAt (by simp)) fun g ↦ hG g z

end IsMomentMap

end SmoothTwoForm

end TauCeti
