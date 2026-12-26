/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Covering.Basic

set_option doc.verso true

/-!
# Lifts between subgroup orbit coverings

For a faithful continuous action on a preconnected space, a subgroup whose orbit
projection is a covering is exactly the set of ambient group elements acting
trivially downstairs. This identifies conjugated subgroups and the ambiguity of
lifts between orbit spaces.

The comparison at one fibre followed by uniqueness of covering lifts adapts the arguments in
[Geometry/Surfaces/Hyperbolic/OriginalMulticutTransportedFrames.lean][OMTFrames]
and [Geometry/Fuchsian/Signature/ActualOrbifoldRigidity.lean][ActualOrbifoldRigidity], under
[LowDimensionalTopology/](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/87c21bb4fc1850e4008020b21dc35b8d2e913655/LowDimensionalTopology),
from
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision [87c21bb4fc1850e4008020b21dc35b8d2e913655][leanlowdimensionaltopology-87c21bb] (Apache
2.0).

[OMTFrames]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/87c21bb4fc1850e4008020b21dc35b8d2e913655/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalMulticutTransportedFrames.lean
[ActualOrbifoldRigidity]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/87c21bb4fc1850e4008020b21dc35b8d2e913655/LowDimensionalTopology/Geometry/Fuchsian/Signature/ActualOrbifoldRigidity.lean
[leanlowdimensionaltopology-87c21bb]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/87c21bb4fc1850e4008020b21dc35b8d2e913655
-/

public section

namespace Subgroup

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [FaithfulSMul G X] [ContinuousConstSMul G X] [PreconnectedSpace X]

/-- A subgroup giving an orbit covering consists precisely of the ambient group
elements whose action induces the identity on the orbit space. -/
theorem mem_iff_quotient_smul_eq (Γ : Subgroup G)
    (hp : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ X))) (a : G) :
    a ∈ Γ ↔ ∀ z : X, (⟦a • z⟧ : MulAction.orbitRel.Quotient Γ X) = ⟦z⟧ := by
  have hsmul (b : Γ) (z : X) : (⟦b • z⟧ : MulAction.orbitRel.Quotient Γ X) = ⟦z⟧ :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨fun ha ↦ hsmul ⟨a, ha⟩, fun hy ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have ha : a = 1 := eq_of_smul_eq_smul fun z : X ↦ (hX.false z).elim
    simpa only [ha] using Γ.one_mem
  · obtain ⟨x⟩ := hX
    obtain ⟨b, hb⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (hy x))
    have he : (fun z : X ↦ a • z) = (fun z : X ↦ b.val • z) :=
      hp.eq_of_comp_eq (continuous_const_smul a) (continuous_const_smul b.val)
        (funext fun z ↦ (hy z).trans (hsmul b z).symm) x hb.symm
    exact (eq_of_smul_eq_smul (congrFun he) : a = b.val).symm ▸ b.property

end Subgroup
