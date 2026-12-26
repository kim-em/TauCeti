/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of a connected component under a right action

Let a group $`G` act on the right on a topological space $`X`, as a left action of $`G^{mop}`,
$`x \mapsto x \cdot g = op g \cdot x`, by continuous maps. Each right translation then permutes the
connected components of $`X` ({name}`ConnectedComponents.instMulActionOfContinuousConstSMul`). The
*component stabilizer* of a point $`x_0` ({forward}`TauCeti.componentStabilizer`) is the subgroup of
the $`g \in G` whose right translation carries $`x_0` into its own connected component, that is, the
stabilizer of the component of $`x_0` for this action. Right translation by such a $`g` preserves
the component, and this can be detected at any point of it
({forward}`TauCeti.smul_mem_connectedComponent_iff`, stated for any action by continuous maps).

When the action is jointly continuous, the component stabilizer contains the identity component
$`G^0`, since the orbit map $`g \mapsto x_0 \cdot g` is continuous
({forward}`TauCeti.connectedComponent_one_subset_componentStabilizer`), and it is all of $`G` when
$`X` is preconnected ({forward}`TauCeti.componentStabilizer_eq_top`).

A locally constant function $`\varepsilon : X \to D` into a left-cancellative monoid which is
equivariant along a monoid homomorphism $`\chi : G \to D`,
$`\varepsilon(x \cdot g) = \varepsilon(x) \chi(g)`, bounds the component stabilizer:
$`\chi` is trivial on it
({forward}`IsLocallyConstant.componentStabilizer_le_ker`), since $`\varepsilon` is constant on the
component of $`x_0`. For instance, a principal bundle with structure group $`O(n)` and an
orientation $`\varepsilon(x \cdot g) = \varepsilon(x) \det g` has component stabilizers inside
$`\operatorname{SO}(n)`.

## Main definitions

* {forward}`TauCeti.componentStabilizer`: the subgroup of the $`g \in G` with $`x_0 \cdot g` in the
  connected component of $`x_0`.

## Main results

* {forward}`TauCeti.smul_mem_connectedComponent_iff`: a continuous map $`x \mapsto c \cdot x`
  carries the component of $`x_0` into itself as soon as it carries one of its points into it.
* {forward}`TauCeti.mem_componentStabilizer_of_mem_connectedComponent`: if $`w` and $`w \cdot g`
  both lie in the component of $`x_0`, then $`g` lies in the component stabilizer of $`x_0`.
* {forward}`TauCeti.connectedComponent_one_subset_componentStabilizer`: for a jointly continuous
  action, the identity component of $`G` lies in the component stabilizer.
* {forward}`IsLocallyConstant.componentStabilizer_le_ker`: a homomorphism $`\chi` along which some
  locally constant function is equivariant is trivial on every component stabilizer.
-/

public section

open MulOpposite Set

namespace TauCeti

section SMul

variable {M X : Type*} [TopologicalSpace X] [SMul M X] [ContinuousConstSMul M X]

/-- A continuous map $`x \mapsto c \cdot x` carries the connected component of a point into the
connected component of its image. -/
theorem smul_mem_connectedComponent {x y : X} (h : y ∈ connectedComponent x) (c : M) :
    c • y ∈ connectedComponent (c • x) :=
  (continuous_const_smul c).image_connectedComponent_subset x (mem_image_of_mem _ h)

/-- *A continuous map $`x \mapsto c \cdot x` carries the component of {lean}`x₀` into itself as soon
as it carries one of its points into it.* -/
theorem smul_mem_connectedComponent_iff {x₀ y : X} (hy : y ∈ connectedComponent x₀) (c : M) :
    c • y ∈ connectedComponent x₀ ↔ c • x₀ ∈ connectedComponent x₀ := by
  have hy' := smul_mem_connectedComponent hy c
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [connectedComponent_eq h, ← connectedComponent_eq hy']
    exact mem_connectedComponent
  · rwa [connectedComponent_eq h]

end SMul

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction Gᵐᵒᵖ X]

section ConstSMul

variable [ContinuousConstSMul Gᵐᵒᵖ X]

variable (G) in
/-- The *component stabilizer* of a point {lean}`x₀` for a right action of {lean}`G` by continuous
maps: the subgroup of the $`g \in G` such that $`x_0 \cdot g` lies in the connected component of
{lean}`x₀`, that is, whose right translation preserves this component. It is the stabilizer of the
component of {lean}`x₀` for the induced action on {lean}`ConnectedComponents X`. -/
noncomputable def componentStabilizer (x₀ : X) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ (ConnectedComponents.mk x₀)).unop

/-- Membership in the component stabilizer: $`x_0 \cdot g` lies in the connected component of
{lean}`x₀`. -/
@[simp]
theorem mem_componentStabilizer_iff {x₀ : X} {g : G} :
    g ∈ componentStabilizer G x₀ ↔ op g • x₀ ∈ connectedComponent x₀ := by
  rw [componentStabilizer, Subgroup.mem_unop, MulAction.mem_stabilizer_iff,
    ConnectedComponents.smul_mk, ConnectedComponents.coe_eq_coe']

/-- *The component stabilizer is detected at any point of the component*: if {lean}`w` and
$`w \cdot g` both lie in the connected component of {lean}`x₀`, then {lean}`g` lies in the component
stabilizer of {lean}`x₀`. -/
theorem mem_componentStabilizer_of_mem_connectedComponent {x₀ w : X}
    (hw : w ∈ connectedComponent x₀) {g : G} (hg : op g • w ∈ connectedComponent x₀) :
    g ∈ componentStabilizer G x₀ :=
  mem_componentStabilizer_iff.2 ((smul_mem_connectedComponent_iff hw (op g)).1 hg)

/-- *Over a preconnected space the component stabilizer is the whole group.* -/
@[simp]
theorem componentStabilizer_eq_top [PreconnectedSpace X] (x₀ : X) :
    componentStabilizer G x₀ = ⊤ :=
  eq_top_iff.2 fun g _ ↦ by
    simp [PreconnectedSpace.connectedComponent_eq_univ]

/-- *An equivariant locally constant function bounds the component stabilizer.* If a locally
constant function $`\varepsilon : X \to D` into a left-cancellative monoid satisfies
$`\varepsilon(x \cdot g) = \varepsilon(x) \chi(g)` for a homomorphism {lean}`χ : G →* D`, then
{lean}`χ` is trivial on the component stabilizer of every point {lean}`x₀`: for $`g` in it,
$`x_0 \cdot g` lies in the component of {lean}`x₀`, on which {lean}`ε` is constant, so
$`\varepsilon(x_0) \chi(g) = \varepsilon(x_0)`. -/
theorem _root_.IsLocallyConstant.componentStabilizer_le_ker {D : Type*} [LeftCancelMonoid D]
    {χ : G →* D} {ε : X → D} (hε : IsLocallyConstant ε)
    (hεχ : ∀ x (g : G), ε (op g • x) = ε x * χ g) (x₀ : X) :
    componentStabilizer G x₀ ≤ χ.ker := fun g hg ↦ by
  have h := hε.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_componentStabilizer_iff.1 hg) mem_connectedComponent
  rw [hεχ] at h
  exact MonoidHom.mem_ker.2 (mul_eq_left.1 h)

end ConstSMul

/-- *The identity component of {lean}`G` stabilizes every component* for a jointly continuous right
action: the orbit map $`g \mapsto x_0 \cdot g` is continuous, so it carries the connected set $`G^0`
into the component of $`x_0 \cdot 1 = x_0`. -/
theorem connectedComponent_one_subset_componentStabilizer [TopologicalSpace G]
    [ContinuousSMul Gᵐᵒᵖ X] (x₀ : X) :
    connectedComponent (1 : G) ⊆ componentStabilizer G x₀ := fun g hg ↦
  mem_componentStabilizer_iff.2 <| by
    simpa using (continuous_op.smul continuous_const).image_connectedComponent_subset
      (f := fun g : G ↦ op g • x₀) 1 (mem_image_of_mem _ hg)

end TauCeti
