/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.Algebra.ConstMulAction.ComponentStabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Connected components of the total space of a principal bundle

Let $`P \to B` be a principal $`G`-bundle whose base $`B` and structure group $`G` are real
manifolds, with charted total space {forward_lean}`TauCeti.ManifoldTotalSpace G P` on which $`G`
acts on the right, $`x \mapsto x \cdot g`, continuously when multiplication of $`G` is
({name}`TauCeti.PrincipalBundle.instContinuousSMul`). Each right translation permutes the connected
components, and the *component stabilizer* of a point $`x_0` ({name}`TauCeti.componentStabilizer`)
is the subgroup of the $`g \in G` whose right translation preserves the component of $`x_0`. It
contains the identity component $`G^0`
({name}`TauCeti.connectedComponent_one_subset_componentStabilizer`). For the trivial bundle
$`B \times G` over a connected base it is $`G^0`; for a connected covering space, viewed as a bundle
with discrete structure group, it is the whole group.

Over a preconnected base, the right translates of the component of $`x_0` cover the total space:
every point is carried into that component by the right action of some element of $`G`
({forward}`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`). Indeed, the set of
points with this property is a union of connected components, hence open and closed since the total
space is locally connected, and it is invariant under the right action, so it is the preimage of an
open and closed subset of the base. Together with the component stabilizer, this describes the
components of the total space: they are the translates of the component of $`x_0`, two translates
$`x_0 \cdot g` and $`x_0 \cdot h` lying in the same component exactly when $`h g^{-1}` lies in the
component stabilizer. Functions on the total space which are constant on components and equivariant
for the right action are thus determined by their value at $`x_0`, which is what the description of
the ineffective kernel of the gauge action in
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel` uses.
Conversely, a function $`F` on $`G` which is invariant under right multiplication by the component
stabilizer defines a locally constant function $`y \mapsto F(b)` on the total space, for any $`b`
carrying $`y` into the component of $`x_0`
({forward}`TauCeti.PrincipalBundle.exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent`).
For a homomorphism $`\chi` from $`G` to $`D` into a group, this gives a locally constant
$`\varepsilon` with $`\varepsilon(y \cdot g) = \varepsilon(y) \chi(g)` exactly when $`\chi` is
trivial on the component stabilizer
({forward}`MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff`); for $`O(n)` and the determinant,
such an $`\varepsilon` is an orientation of the bundle. The charted total space of a fibre bundle of
manifolds is locally connected
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected")}`TauCeti.ManifoldTotalSpace.locallyConnectedSpace`
in {module -checked}`TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected`), so these results
apply to it.

## Main results

* {forward}`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`: over a preconnected
  base, every point of the total space has a right translate in the component of $`x_0`.
* {forward}`TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`: over a preconnected base, the
  component stabilizer is the whole group exactly when the total space is connected.
* {forward}`TauCeti.PrincipalBundle.exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent`:
  a function on $`G` invariant under the component stabilizer of $`x_0` defines a locally constant
  function on the total space.
* {forward}`MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff`: a homomorphism $`\chi` from
  $`G` to a group admits a locally constant $`\chi`-equivariant function on the total space exactly
  when it is trivial on the component stabilizer.

## References

* S. Kobayashi, K. Nomizu, _Foundations of Differential Geometry I_, Interscience, 1963,
  Chapter II, §7 (reduction of a principal bundle over a connected base to a connected
  component of its total space).
-/

public section

open Bundle MulOpposite
open scoped Manifold Topology

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TopologicalSpace B] [TopologicalSpace G]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] [ContinuousMul G]

/-- *The right translates of one component cover the total space*, over a preconnected base and for
a locally connected total space, such as the total space of a principal bundle of manifolds
({name (scope := "TauCeti.Geometry.Manifold.Topology")}`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`):
every point {lean}`y` has a right translate $`y \cdot g` in the connected component of {lean}`x₀`.
The set of such points is a union of components, hence open and closed, and it is invariant under
the right action; so it is the preimage of an open and closed subset of the base, which contains the
base point of {lean}`x₀` and is therefore everything. -/
theorem exists_op_smul_mem_connectedComponent [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] (x₀ y : ManifoldTotalSpace G P) :
    ∃ g : G, op g • y ∈ connectedComponent x₀ := by
  let f : ManifoldTotalSpace G P → Prop := fun y ↦ ∃ g : G, op g • y ∈ connectedComponent x₀
  -- `f` is constant on components: a translate of a point of the component of `z` lies in the
  -- component of the same translate of `z`.
  have hcomp {y z : ManifoldTotalSpace G P} (hy : y ∈ connectedComponent z) : f z → f y :=
    fun ⟨g, hg⟩ ↦ ⟨g, connectedComponent_eq hg ▸ smul_mem_connectedComponent hy (op g)⟩
  have hlc : IsLocallyConstant f := IsLocallyConstant.of_constant_on_connected_components
    fun _ _ hz ↦ propext ⟨hcomp (connectedComponent_eq_iff_mem.1 (connectedComponent_eq hz)),
      hcomp hz⟩
  -- `f` is invariant under the right action, so constant along the fibres.
  have hfib (y z : ManifoldTotalSpace G P)
      (h : ManifoldTotalSpace.proj G P y = ManifoldTotalSpace.proj G P z) : f y = f z := by
    obtain ⟨k, rfl⟩ := exists_op_smul_eq_of_proj_eq h
    refine propext ⟨fun ⟨g, hg⟩ ↦ ⟨k⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨k * g, ?_⟩⟩
    · simpa [smul_smul, ← op_mul] using hg
    · simpa [smul_smul, ← op_mul] using hg
  have hx₀ : f x₀ := ⟨1, by simpa using mem_connectedComponent⟩
  exact (ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq hlc hfib y x₀).mpr hx₀

/-- *The component stabilizer is the whole group exactly when the total space is connected*, over a
preconnected base and for a locally connected total space. If every $`g` preserves the component of
{lean}`x₀`, then a point $`y` with a translate $`y \cdot g` in that component lies in it itself,
since $`y = (y \cdot g) \cdot g^{-1}`; and every point has such a translate
({name}`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`). -/
theorem componentStabilizer_eq_top_iff [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] (x₀ : ManifoldTotalSpace G P) :
    componentStabilizer G x₀ = ⊤ ↔ PreconnectedSpace (ManifoldTotalSpace G P) := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ componentStabilizer_eq_top x₀⟩
  have hall : connectedComponent x₀ = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨g, hg⟩ := exists_op_smul_mem_connectedComponent x₀ y
    have hinv := mem_componentStabilizer_iff.1 (h ▸ Subgroup.mem_top g⁻¹ :
      g⁻¹ ∈ componentStabilizer G x₀)
    simpa [smul_smul, ← op_mul] using (smul_mem_connectedComponent_iff hg (op g⁻¹)).2 hinv
  rw [← hall]
  exact isPreconnected_connectedComponent

/-- *A function on {lean}`G` invariant under the component stabilizer of {lean}`x₀` defines a
locally constant function on the total space*, over a preconnected base and for a locally connected
total space. If $`F(b) = F(b')` whenever $`b^{-1} b'` lies in the component stabilizer of
{lean}`x₀`, there is a locally constant $`f` with $`f(y) = F(b)` whenever $`y \cdot b` lies in the
component of {lean}`x₀`. Every point $`y` has such a right translate
({name}`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`), two choices of $`b` differ
by an element of the component stabilizer, and $`f` is constant on the open set of points carried
into the component of {lean}`x₀` by the same $`b`. -/
theorem exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] {α : Type*} {x₀ : ManifoldTotalSpace G P}
    {F : G → α} (hF : ∀ b b', b⁻¹ * b' ∈ componentStabilizer G x₀ → F b = F b') :
    ∃ f : ManifoldTotalSpace G P → α, IsLocallyConstant f ∧
      ∀ y b, op b • y ∈ connectedComponent x₀ → f y = F b := by
  choose a ha using fun y ↦ exists_op_smul_mem_connectedComponent x₀ y
  -- The value `F(b)` does not depend on the element `b` carrying `y` into the component of `x₀`.
  have key {y : ManifoldTotalSpace G P} {b : G} (hb : op b • y ∈ connectedComponent x₀) :
      F (a y) = F b :=
    hF _ _ (mem_componentStabilizer_of_mem_connectedComponent (ha y)
      (by simpa [smul_smul, ← op_mul] using hb))
  refine ⟨fun y ↦ F (a y), (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_, fun _ _ ↦ key⟩
  exact Filter.eventually_of_mem ((isOpen_connectedComponent.preimage
    (continuous_const_smul (op (a y)))).mem_nhds (ha y)) fun _ hz ↦ key hz

/-- *Equivariant locally constant functions on the total space.* Over a preconnected base and for a
locally connected total space, let {lean}`χ : G →* D` be a homomorphism into any group. There is a
locally constant function $`\varepsilon` on the total space with
$`\varepsilon(y \cdot g) = \varepsilon(y) \chi(g)` exactly when {lean}`χ` is trivial on the
component stabilizer of {lean}`x₀`. One direction is
{name}`IsLocallyConstant.componentStabilizer_le_ker`. Conversely, put
$`\varepsilon(y) = \chi(b)^{-1}` for any $`b` carrying $`y` into the component of {lean}`x₀`
({name}`TauCeti.PrincipalBundle.exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent`):
then $`g^{-1} b` carries $`y \cdot g` there, so
$`\varepsilon(y \cdot g) = \chi(g^{-1} b)^{-1} = \varepsilon(y) \chi(g)`.

For $`G = O(n)` and $`\chi = \det`, such an $`\varepsilon` is an orientation of the bundle, a
trivialization of its orientation character. -/
theorem _root_.MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff [PreconnectedSpace B]
    [LocallyConnectedSpace (ManifoldTotalSpace G P)] {D : Type*} [Group D] (χ : G →* D)
    (x₀ : ManifoldTotalSpace G P) :
    (∃ ε : ManifoldTotalSpace G P → D, IsLocallyConstant ε ∧ ∀ y g, ε (op g • y) = ε y * χ g) ↔
      componentStabilizer G x₀ ≤ χ.ker := by
  refine ⟨fun ⟨ε, hε, hεχ⟩ ↦ hε.componentStabilizer_le_ker hεχ x₀,
    fun h ↦ ?_⟩
  -- `b ↦ χ(b)⁻¹` is invariant under right multiplication by the component stabilizer.
  obtain ⟨ε, hε, hεF⟩ := exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent
    (x₀ := x₀) (F := fun b ↦ (χ b)⁻¹) fun b b' hb ↦ by
      have hb' := MonoidHom.mem_ker.1 (h hb)
      rw [map_mul, map_inv, inv_mul_eq_one] at hb'
      rw [hb']
  refine ⟨ε, hε, fun y g ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_op_smul_mem_connectedComponent x₀ y
  have hgb : op (g⁻¹ * b) • op g • y ∈ connectedComponent x₀ := by
    simpa [smul_smul, ← op_mul] using hb
  rw [hεF _ _ hgb, hεF _ _ hb, map_mul, map_inv, mul_inv_rev, inv_inv]

end PrincipalBundle

end TauCeti
