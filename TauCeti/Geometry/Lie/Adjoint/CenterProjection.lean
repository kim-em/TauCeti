/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CenterProjection
public import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.Subgroup.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection onto the centre of the Lie algebra of a compact Lie group

Let $`G` be a compact finite-dimensional real Lie group, possibly disconnected, with Lie algebra
$`\mathfrak{g}`, the tangent space at the identity. The centre $`\mathfrak{z}` of $`\mathfrak{g}`
and the derived algebra $`[\mathfrak{g}, \mathfrak{g}]` complement one another,
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`
({name}`TauCeti.Lie.isCompl_center_derivedSeries_one_groupLieAlgebra`). This file specializes the
projection {name}`LieAlgebra.centerProjection` of a Lie algebra onto its centre along its derived
algebra to the continuous linear map

$`p_{\mathfrak{z}} : \mathfrak{g} \to \mathfrak{g}`

({forward}`TauCeti.Lie.centerProjection`). It vanishes on brackets and its values are central, so
$`p_{\mathfrak{z}}([X, Y]) = 0` and $`[X, p_{\mathfrak{z}}(Y)] = 0`.

The adjoint action $`\operatorname{Ad}(g)` of every $`g \in G` is a Lie algebra automorphism of
$`\mathfrak{g}`, so it preserves both the centre and the derived algebra, and hence commutes with
the projection:

$`p_{\mathfrak{z}}(\operatorname{Ad}(g) X) = \operatorname{Ad}(g)(p_{\mathfrak{z}}(X))`

({forward}`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`). This holds for every element
of $`G`, not only for the identity component. The projection is in general _not_ invariant,
$`p_{\mathfrak{z}} \circ \operatorname{Ad}(g) \ne p_{\mathfrak{z}}`: on the centre,
$`\operatorname{Ad}(g)` acts through the component group $`G / G^0`
({name}`TauCeti.Lie.componentGroupCenterRepresentation`), and in the orthogonal group $`O(2)` a
reflection acts on the one-dimensional Lie algebra $`\mathfrak{so}(2) = \mathfrak{z}` by $`-1`. So
$`p_{\mathfrak{z}}` is an equivariant map from the adjoint representation to the representation of
$`G` on $`\mathfrak{z}`, which is what makes the central part $`p_{\mathfrak{z}} \circ F_A` of the
curvature of a connection a form with values in the flat bundle
$`P \times_{\operatorname{Ad}} \mathfrak{z}` associated with a principal bundle.

Equivariance also splits fixed vectors. For a homomorphism $`\rho : \Gamma \to G` from a group
$`\Gamma`, for instance the holonomy of a flat bundle, $`p_{\mathfrak{z}}` maps vectors fixed by
$`\operatorname{Ad} \circ \rho` to fixed vectors, so
$`\mathfrak{g}^{\Gamma} = \mathfrak{z}^{\Gamma} \oplus [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`. When
$`G` is connected, $`\Gamma` fixes all of $`\mathfrak{z}`, and
$`\dim \mathfrak{g}^{\Gamma} = \dim \mathfrak{z} + \dim [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`.

## Main definitions

* {forward}`TauCeti.Lie.centerProjection`: the projection $`p_{\mathfrak{z}}` of $`\mathfrak{g}`
  onto its centre along $`[\mathfrak{g}, \mathfrak{g}]`.

## Main results

* {forward}`TauCeti.Lie.centerProjection_apply_mem_center`,
  {forward}`TauCeti.Lie.centerProjection_apply_eq_self_iff`,
  {forward}`TauCeti.Lie.centerProjection_apply_eq_zero_iff`: the range of $`p_{\mathfrak{z}}` is
  $`\mathfrak{z}`, on which it is the identity, and its kernel is $`[\mathfrak{g}, \mathfrak{g}]`.
* {forward}`TauCeti.Lie.centerProjection_lie`, {forward}`TauCeti.Lie.lie_centerProjection`:
  $`p_{\mathfrak{z}}` kills brackets and its values are central.
* {forward}`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`: $`p_{\mathfrak{z}}` commutes
  with the adjoint action of every element of $`G`.
* {forward}`TauCeti.Lie.invariants_adjointRepresentation_comp_eq_sup`,
  {forward}`TauCeti.Lie.finrank_invariants_adjointRepresentation_comp`: for a homomorphism
  $`\rho : \Gamma \to G`, the vectors fixed by $`\operatorname{Ad} \circ \rho` are the sum of the
  fixed vectors in $`\mathfrak{z}` and in $`[\mathfrak{g}, \mathfrak{g}]`, so
  $`\dim \mathfrak{g}^{\Gamma} = \dim \mathfrak{z}^{\Gamma} + \dim [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`.
* {forward}`TauCeti.Lie.finrank_invariants_adjointRepresentation_comp_of_preconnectedSpace`: for
  connected $`G` all of $`\mathfrak{z}` is fixed, and
  $`\dim \mathfrak{g}^{\Gamma} = \dim \mathfrak{z} + \dim [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapters 1–3, Springer, 1989, Chapter I, §6.4
  (reductive Lie algebras: $`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke Math. J. 80
  (1995), 737–756, §1 (the central part of the curvature for a compact structure group).
-/

public section

noncomputable section

open LieAlgebra Module
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (I G) in
/-- The *projection $`p_{\mathfrak{z}}` onto the centre* of the Lie algebra $`\mathfrak{g}` of a
compact Lie group, along the derived algebra $`[\mathfrak{g}, \mathfrak{g}]`, as a continuous linear
map: {name}`LieAlgebra.centerProjection` for the splitting
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`. -/
def centerProjection : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  haveI : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap <|
    LieAlgebra.centerProjection (isCompl_center_derivedSeries_one_groupLieAlgebra I G)

/-- The projection onto the centre is the projection of
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]` onto its first summand. -/
theorem centerProjection_apply (X : GroupLieAlgebra I G) :
    centerProjection I G X =
      LieAlgebra.centerProjection (isCompl_center_derivedSeries_one_groupLieAlgebra I G) X :=
  (rfl)

/-- The projection onto the centre takes central values. -/
theorem centerProjection_apply_mem_center (X : GroupLieAlgebra I G) :
    centerProjection I G X ∈ center ℝ (GroupLieAlgebra I G) :=
  LieAlgebra.centerProjection_apply_mem_center _ X

/-- The projection onto the centre fixes exactly the central elements. -/
@[simp]
theorem centerProjection_apply_eq_self_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = X ↔ X ∈ center ℝ (GroupLieAlgebra I G) :=
  LieAlgebra.centerProjection_apply_eq_self_iff _

/-- The projection onto the centre vanishes exactly on the derived algebra. -/
@[simp]
theorem centerProjection_apply_eq_zero_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = 0 ↔ X ∈ derivedSeries ℝ (GroupLieAlgebra I G) 1 :=
  LieAlgebra.centerProjection_apply_eq_zero_iff _

/-- The projection onto the centre is idempotent. -/
@[simp]
theorem centerProjection_centerProjection (X : GroupLieAlgebra I G) :
    centerProjection I G (centerProjection I G X) = centerProjection I G X :=
  LieAlgebra.centerProjection_centerProjection _ X

/-- *The projection onto the centre kills brackets*: $`p_{\mathfrak{z}}([X, Y]) = 0`. -/
@[simp]
theorem centerProjection_lie (X Y : GroupLieAlgebra I G) : centerProjection I G ⁅X, Y⁆ = 0 :=
  LieAlgebra.centerProjection_lie _ X Y

/-- *The values of the projection onto the centre are central*: $`[X, p_{\mathfrak{z}}(Y)] = 0`. -/
@[simp]
theorem lie_centerProjection (X Y : GroupLieAlgebra I G) : ⁅X, centerProjection I G Y⁆ = 0 :=
  LieAlgebra.lie_centerProjection _ X Y

/-- *The projection onto the centre commutes with the adjoint action* of every element of the group,
$`p_{\mathfrak{z}}(\operatorname{Ad}(g) X) = \operatorname{Ad}(g)(p_{\mathfrak{z}}(X))`:
$`\operatorname{Ad}(g)` is a Lie algebra automorphism, so it preserves both the centre and the
derived algebra. No connectedness of {lean}`G` is needed. -/
theorem centerProjection_adjointContinuousLinearMap (g : G) (X : GroupLieAlgebra I G) :
    centerProjection I G (adjointContinuousLinearMap (I := I) g X) =
      adjointContinuousLinearMap (I := I) g (centerProjection I G X) := by
  rw [← tangentAd_apply, ← tangentAd_apply]
  exact LieAlgebra.centerProjection_map _ (tangentAd g) X

/-! ### Invariants of the adjoint action along a homomorphism -/

section Invariants

variable {Γ : Type*} [Group Γ] (ρ : Γ →* G)

/-- *The vectors fixed by $`\operatorname{Ad} \circ \rho` split along
$`\mathfrak{g} = \mathfrak{z} \oplus [\mathfrak{g}, \mathfrak{g}]`.* For a homomorphism
$`\rho : \Gamma \to G`, every vector of $`\mathfrak{g}` fixed by all
$`\operatorname{Ad}(\rho(\gamma))` is the sum of a fixed central vector and of a fixed vector of the
derived algebra: $`p_{\mathfrak{z}}` commutes with the adjoint action, so it maps fixed vectors to
fixed vectors. -/
theorem invariants_adjointRepresentation_comp_eq_sup :
    Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) =
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
        Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule := by
  refine le_antisymm (fun X hX ↦ ?_) (sup_le inf_le_left inf_le_left)
  have hp : centerProjection I G X ∈
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) := fun γ ↦ by
    have h := hX γ
    rw [MonoidHom.comp_apply, adjointRepresentation_apply] at h ⊢
    rw [← centerProjection_adjointContinuousLinearMap, h]
  refine Submodule.mem_sup.2 ⟨_, ⟨hp, centerProjection_apply_mem_center X⟩,
    X - centerProjection I G X, ⟨sub_mem hX hp, centerProjection_apply_eq_zero_iff.1 ?_⟩,
    add_sub_cancel _ _⟩
  rw [map_sub, centerProjection_centerProjection, sub_self]

/-- *The dimension of the vectors fixed by $`\operatorname{Ad} \circ \rho`* is the sum of the
dimensions of its fixed central vectors and of its fixed vectors in the derived algebra:
$`\dim \mathfrak{g}^{\Gamma} = \dim \mathfrak{z}^{\Gamma} + \dim [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`.
-/
theorem finrank_invariants_adjointRepresentation_comp :
    finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) =
      finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdisj := (isCompl_center_derivedSeries_one_groupLieAlgebra I G).disjoint
  rw [← LieSubmodule.disjoint_toSubmodule] at hdisj
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,
    (hdisj.mono inf_le_right inf_le_right).eq_bot, finrank_bot, add_zero,
    ← invariants_adjointRepresentation_comp_eq_sup]

variable [PreconnectedSpace G]

/-- *The dimension of the vectors fixed by $`\operatorname{Ad} \circ \rho` for a connected group*:
$`\dim \mathfrak{g}^{\Gamma} = \dim \mathfrak{z} + \dim [\mathfrak{g}, \mathfrak{g}]^{\Gamma}`. -/
theorem finrank_invariants_adjointRepresentation_comp_of_preconnectedSpace :
    finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) =
      finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_invariants_adjointRepresentation_comp,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

end Invariants

end TauCeti.Lie
