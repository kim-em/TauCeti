/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.Topology.Algebra.GroupAction.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental-group quotient of the universal cover

The fundamental group of a path-connected, locally path-connected space acts on its based-path
universal cover. Two points of the universal cover have the same
endpoint exactly when they belong to the same orbit. The endpoint projection therefore descends to
a homeomorphism

$`\operatorname{UniversalCover}(x_0) / \operatorname{FundamentalGroup}(X, x_0) \simeq_{t} X` (a
homeomorphism).

This is the topological quotient statement associated to the universal cover. It uses the actual
fundamental-group action on based path classes, rather than first replacing that action by the
isomorphic deck-transformation group.

## Main declaration

* {forward}`TauCeti.UniversalCover.orbitQuotientHomeomorph`: the fundamental-group orbit quotient of
  the universal cover is homeomorphic to the base.

## References

Compare Hatcher, _Algebraic Topology_, Section 1.3, especially Propositions 1.39 and 1.40. The
based-path construction and action are adapted from Kim Morrison's
[mathlib4#38292](https://github.com/leanprover-community/mathlib4/pull/38292).
-/

public section
noncomputable section

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- *The quotient of the universal cover by its fundamental-group action is homeomorphic to the
base space.* The homeomorphism sends the orbit of a based path to its endpoint. -/
noncomputable def orbitQuotientHomeomorph (x₀ : X) :
    MulAction.orbitRel.Quotient (FundamentalGroup X x₀) (UniversalCover x₀) ≃ₜ X :=
  let hq := (isOpenMap_proj x₀).isQuotientMap (continuous_proj x₀) proj_surjective
  hq.orbitRelQuotientHomeomorph (fun _ _ ↦ proj_eq_iff_mem_orbit)

/-- On an orbit representative, the quotient homeomorphism is the endpoint projection. -/
@[simp]
lemma orbitQuotientHomeomorph_mk (x₀ : X) (p : UniversalCover x₀) :
    orbitQuotientHomeomorph x₀
        (Quotient.mk'' p :
          MulAction.orbitRel.Quotient (FundamentalGroup X x₀) (UniversalCover x₀)) =
      proj p := by
  unfold orbitQuotientHomeomorph
  exact Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ p

/-- The inverse quotient homeomorphism sends an endpoint to the orbit of any lift with that
endpoint. -/
@[simp]
lemma orbitQuotientHomeomorph_symm_apply_proj (x₀ : X) (p : UniversalCover x₀) :
    (orbitQuotientHomeomorph x₀).symm (proj p) =
      (Quotient.mk'' p :
        MulAction.orbitRel.Quotient (FundamentalGroup X x₀) (UniversalCover x₀)) := by
  unfold orbitQuotientHomeomorph
  exact Topology.IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply _ _ p

end TauCeti.UniversalCover
