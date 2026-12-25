/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.LinearPMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant submodules and restrictions of partial linear maps

A partial linear map $`A` from $`E` to $`F`, semilinear with respect to $`\sigma` that maps
$`\operatorname{dom}(A) \cap U` into $`V`, for submodules $`U` of $`E` and $`V` of $`F`, restricts
to a partial linear map {forward}`LinearPMap.restrict` of $`A` and a hypothesis hUV from $`U` to
$`V`, whose domain consists of the vectors of $`U` lying in $`\operatorname{dom}(A)` and whose
action is that of $`A`. For a linear $`A` the graph of the restriction is the preimage of the graph
of $`A` under the inclusion $`U \times V \to E \times F`, which is how closedness passes to
restrictions.

The main case is that of a submodule $`U` invariant under a partial linear map $`A` from $`E` to
$`E`, linear over $`R`, meaning that $`A` maps $`\operatorname{dom}(A) \cap U` into $`U`; then
{name}`LinearPMap.restrict` of $`A` and {name}`LinearPMap.IsInvariant.apply_mem` of hU is a partial
linear map on $`U`.

The restrictions to invariant submodules are the reduced parts of an unbounded operator along a
reducing subspace, the operation by which spectral questions about a self-adjoint operator split
along an orthogonal decomposition of the space.

## Main definitions

* {forward}`LinearPMap.IsInvariant` of $`A` and $`U`: the submodule $`U` is invariant under the
  partial linear map $`A`.
* {forward}`LinearPMap.restrict` of $`A` and hUV: the restriction of $`A` to a partial linear map
  from $`U` to $`V`.

## Main results

* {forward}`LinearPMap.mem_restrict_domain` and {forward}`LinearPMap.coe_restrict_apply`: the domain
  and the action of a restriction.
* {forward}`LinearPMap.restrict_domain_eq_top_iff`: the restriction is everywhere defined exactly
  when its source submodule is contained in the original domain.
* {forward}`LinearPMap.graph_restrict`: the graph of a restriction is the preimage of the graph of
  $`A`.
* {forward}`LinearPMap.isInvariant_toPMap_top_iff`: for an everywhere-defined map, invariance is
  membership in {name}`Module.End.invtSubmodule`.

## References

K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Section 1.4.
-/

public section

namespace LinearPMap

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- A submodule {lean}`U` is invariant under a partial linear map {lean}`A` when {lean}`A` maps
every domain vector lying in {lean}`U` back into {lean}`U`, that is,
$`A(\operatorname{dom}(A) \cap U) \subseteq U`. -/
def IsInvariant (A : E →ₗ.[R] E) (U : Submodule R E) : Prop :=
  ∀ x : A.domain, (x : E) ∈ U → A x ∈ U

/-- Unfold {name}`LinearPMap.IsInvariant`. -/
theorem isInvariant_iff {A : E →ₗ.[R] E} {U : Submodule R E} :
    A.IsInvariant U ↔ ∀ x : A.domain, (x : E) ∈ U → A x ∈ U :=
  Iff.rfl

/-- An invariant submodule contains the image of each of its domain vectors. -/
theorem IsInvariant.apply_mem {A : E →ₗ.[R] E} {U : Submodule R E} (hU : A.IsInvariant U)
    (x : A.domain) (hx : (x : E) ∈ U) : A x ∈ U :=
  hU x hx

/-- For an everywhere-defined linear map, invariance of a submodule in the sense of partial maps is
invariance in the sense of {name}`Module.End.invtSubmodule`. -/
theorem isInvariant_toPMap_top_iff (f : Module.End R E) (U : Submodule R E) :
    (f.toPMap ⊤).IsInvariant U ↔ U ∈ f.invtSubmodule := by
  rw [Module.End.mem_invtSubmodule]
  exact ⟨fun h x hx ↦ h ⟨x, Submodule.mem_top⟩ hx, fun h x hx ↦ h hx⟩

/-- The restriction of a partial linear map {lean}`A : E →ₛₗ.[σ] F` to submodules {lean}`U` of
{lean}`E` and {lean}`V` of {lean}`F` such that {lean}`A` maps every domain vector lying in {lean}`U`
into {lean}`V`: the partial linear map from {lean}`U` to {lean}`V` whose domain consists of the
vectors of {lean}`U` lying in $`\operatorname{dom}(A)`, acting as {lean}`A`. For an invariant
submodule {lean}`U` of an endomorphism, this is {name}`LinearPMap.restrict` of $`A` and
{name}`LinearPMap.IsInvariant.apply_mem` of hU. -/
def restrict (A : E →ₛₗ.[σ] F) {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) : U →ₛₗ.[σ] V where
  domain := A.domain.comap U.subtype
  toFun := (A.toFun ∘ₛₗ U.subtype.restrict fun _ hx ↦ hx).codRestrict V fun x ↦ hUV _ x.val.property

section Restrict

variable {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
  (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V)

/-- The domain of the restriction is the preimage of $`\operatorname{dom}(A)` under the inclusion of
{lean}`U`. -/
theorem restrict_domain : (A.restrict hUV).domain = A.domain.comap U.subtype :=
  (rfl)

/-- A vector of {lean}`U` lies in the domain of the restriction exactly when it lies in
$`\operatorname{dom}(A)`. -/
@[simp]
theorem mem_restrict_domain {x : U} : x ∈ (A.restrict hUV).domain ↔ (x : E) ∈ A.domain := by
  rw [restrict_domain, Submodule.mem_comap, Submodule.subtype_apply]

/-- A restriction is everywhere defined exactly when its source submodule lies in the original
domain. No invariance or linearity beyond the semilinear restriction is needed. -/
@[simp]
theorem restrict_domain_eq_top_iff : (A.restrict hUV).domain = ⊤ ↔ U ≤ A.domain := by
  rw [restrict_domain]
  exact Submodule.comap_subtype_eq_top

/-- The restriction acts as the original partial linear map. -/
@[simp]
theorem coe_restrict_apply (x : (A.restrict hUV).domain) :
    ((A.restrict hUV x : V) : F) = A ⟨x, (mem_restrict_domain hUV).1 x.property⟩ :=
  (rfl)

end Restrict


/-- The graph of the restriction is the preimage of the graph of {lean}`A` under the inclusion
$`U \times V \to E \times F`. -/
theorem graph_restrict [Module R F] {A : E →ₗ.[R] F} {U : Submodule R E} {V : Submodule R F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) :
    (A.restrict hUV).graph = A.graph.comap (U.subtype.prodMap V.subtype) := by
  ext ⟨x, y⟩
  simp only [mem_graph_iff, Submodule.mem_comap, LinearMap.prodMap_apply, Submodule.subtype_apply,
    Subtype.exists, mem_restrict_domain, Subtype.ext_iff, coe_restrict_apply]
  exact ⟨fun ⟨z, _, hz, hzx, hzy⟩ ↦ ⟨z, hz, hzx, hzy⟩,
    fun ⟨z, hz, hzx, hzy⟩ ↦ ⟨z, hzx ▸ x.property, hz, hzx, hzy⟩⟩

end LinearPMap
