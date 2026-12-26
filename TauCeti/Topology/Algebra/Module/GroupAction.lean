/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Algebra.Module.Submodule.GroupAction
public import TauCeti.Topology.Algebra.Module.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous actions on a topological module

Let a monoid $`\Gamma` act continuously and $`R`-linearly on a topological $`R`-module $`M`.
Two compactness arguments, both instances of the tube lemma, control the interaction of the
action with the open submodules of $`M`.

* When $`\Gamma` is compact, the invariant core $`\operatorname{invariantCore}_{\Gamma}(V)` of an
  open submodule $`V` is open: the set of pairs $`(\gamma, x)` with $`\gamma \cdot x \in V` is an
  open neighbourhood of $`\Gamma \times \{0\}`, so it contains a tube $`\Gamma \times W`, and $`W`
  lies in the core. Hence the $`\Gamma`-invariant open submodules are cofinal among the open
  submodules; in a linearly topologized module they form a basis of neighbourhoods of zero, so
  continuity into $`M` and equality in a Hausdorff $`M` can both be tested modulo the invariant open
  submodules.
* When $`\Gamma` is a group and $`M` is compact, the action on the quotient $`M / V` by an invariant
  open submodule $`V` has open kernel: the set of pairs $`(\gamma, x)` with
  $`\gamma \cdot x - x \in V` is an open neighbourhood of $`\{1\} \times M`, so it contains a tube
  $`U \times M`, and $`U` lies in the kernel. The kernel is recorded as the open normal subgroup
  {forward}`Submodule.quotientActionKernel` hV hVo (built from the invariance hypothesis hV and the
  openness hypothesis hVo).

These are the two facts that turn a compact module with a continuous action of a profinite group
$`\Gamma` into a module over the completed group algebra of $`\Gamma`: the action on each finite
quotient $`M / V` factors through a finite quotient of $`\Gamma`, and the quotients $`M / V` by the
invariant open $`V` determine $`M`.

## Main definitions

* {forward}`Submodule.quotientActionKernel`: the kernel of the action of $`\Gamma` on the quotient
  by an invariant open submodule of a compact module, as an open normal subgroup of $`\Gamma`.

## Main results

* {forward}`Submodule.isOpen_invariantCore`: for compact $`\Gamma`, the invariant core of an open
  submodule is open.
* {forward}`Submodule.isOpen_ker_quotientToModuleEnd`: for compact $`M`, the action on the quotient
  by an invariant open submodule has open kernel.
* {forward}`TauCeti.IsLinearTopology.continuous_iff_forall_invariant_continuous_mkQ`,
  {forward}`TauCeti.IsLinearTopology.eq_of_forall_invariant_mkQ_eq`: for compact $`\Gamma`,
  continuity into a linearly topologized $`M`, and equality in a $`T_1` one, can be tested modulo
  the $`\Gamma`-invariant open submodules.
* {forward}`TauCeti.IsCompactModule.exists_le_ker_quotientToModuleEnd`,
  {forward}`TauCeti.IsCompactModule.eq_of_forall_invariant_mkQ_eq`: the open-kernel and separation
  statements for compact modules, over a compact ring in the separation statement.
-/

public section

open Topology

namespace Submodule

section Monoid

variable {Γ R M : Type*} [Monoid Γ] [TopologicalSpace Γ] [Ring R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DistribMulAction Γ M] [SMulCommClass Γ R M] [ContinuousSMul Γ M]

variable (Γ) in
/-- *Invariant cores of open submodules are open* when the acting monoid is compact: by the
tube lemma, a neighbourhood of $`0` is carried into {lean}`V` by the whole of {lean}`Γ`. -/
theorem isOpen_invariantCore [CompactSpace Γ] [SeparatelyContinuousAdd M] (V : Submodule R M)
    (hV : IsOpen (V : Set M)) : IsOpen (V.invariantCore Γ : Set M) := by
  have hS : IsOpen {q : Γ × M | q.1 • q.2 ∈ V} := hV.preimage continuous_smul
  obtain ⟨u, w, -, hw, hu, h0w, huw⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton : IsCompact ({0} : Set M)) hS fun q hq ↦ by
      rw [Set.mem_prod, Set.mem_singleton_iff] at hq
      simp [hq.2]
  refine (V.invariantCore Γ).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    (Filter.mem_of_superset (hw.mem_nhds (h0w rfl)) fun x hx ↦ ?_)
  simpa [mem_invariantCore] using fun γ ↦ huw (Set.mk_mem_prod (hu (Set.mem_univ γ)) hx)

end Monoid

section Group

variable {Γ R M : Type*} [Group Γ] [TopologicalSpace Γ] [Ring R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DistribMulAction Γ M] [SMulCommClass Γ R M] [ContinuousSMul Γ M]
  [SeparatelyContinuousMul Γ] [CompactSpace M] [IsTopologicalAddGroup M] {V : Submodule R M}

/-- *The action on an open quotient has open kernel* when the module is compact: by the tube
lemma, a neighbourhood of $`1` moves every element of {lean}`M` by an element of {lean}`V`. -/
theorem isOpen_ker_quotientToModuleEnd (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V)
    (hVo : IsOpen (V : Set M)) : IsOpen ((quotientToModuleEnd hV).ker : Set Γ) := by
  have hS : IsOpen {q : Γ × M | q.1 • q.2 - q.2 ∈ V} :=
    hVo.preimage (continuous_smul.sub continuous_snd)
  obtain ⟨u, w, hu, -, h1u, hw, huw⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({1} : Set Γ)) isCompact_univ hS fun q hq ↦ by
      rw [Set.mem_prod, Set.mem_singleton_iff] at hq
      simp [hq.1]
  refine (quotientToModuleEnd hV).ker.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (hu.mem_nhds (h1u rfl)) fun γ hγ ↦ ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.mem_mker, mem_mker_quotientToModuleEnd]
  exact fun x ↦ huw (Set.mk_mem_prod hγ (hw (Set.mem_univ x)))

/-- The kernel of the action of {lean}`Γ` on the quotient of a compact module by an invariant open
submodule, as an open normal subgroup of {lean}`Γ`. -/
def quotientActionKernel (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) (hVo : IsOpen (V : Set M)) :
    OpenNormalSubgroup Γ where
  toSubgroup := (quotientToModuleEnd hV).ker
  isOpen' := isOpen_ker_quotientToModuleEnd hV hVo

@[simp]
theorem quotientActionKernel_toSubgroup (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V)
    (hVo : IsOpen (V : Set M)) :
    (quotientActionKernel hV hVo).toSubgroup = (quotientToModuleEnd hV).ker :=
  (rfl)

end Group

end Submodule

namespace TauCeti

section LinearTopology

variable {Γ R M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CompactSpace Γ] [Ring R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
  [ContinuousSMul Γ M] [IsLinearTopology R M]

variable (Γ R) in
/-- *Continuity modulo the invariant open submodules.* For a compact monoid acting continuously on a
linearly topologized topological module {lean}`M`, a map into {lean}`M` is continuous exactly when
it is continuous modulo every {lean}`Γ`-invariant open submodule. -/
theorem IsLinearTopology.continuous_iff_forall_invariant_continuous_mkQ [IsTopologicalAddGroup M]
    {X : Type*} [TopologicalSpace X] {f : X → M} :
    Continuous f ↔ ∀ V : Submodule R M, IsOpen (V : Set M) → (∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) →
      Continuous (V.mkQ ∘ f) := by
  refine ⟨fun hf V _ _ ↦ V.continuous_mkQ.comp hf, fun h ↦
    (IsLinearTopology.continuous_iff_forall_continuous_mkQ R).2 fun N hN ↦ ?_⟩
  have := Submodule.Quotient.discreteTopology_of_isOpen _ (N.isOpen_invariantCore Γ hN)
  have hf : N.mkQ ∘ f = Submodule.factor (N.invariantCore_le Γ) ∘ ((N.invariantCore Γ).mkQ ∘ f) :=
    funext fun x ↦ (Submodule.factor_mk _ _).symm
  rw [hf]
  exact continuous_of_discreteTopology.comp
    (h _ (N.isOpen_invariantCore Γ hN) fun γ _ hx ↦ Submodule.smul_mem_invariantCore γ hx)

variable (Γ) in
/-- *Separation by the invariant open submodules.* For a compact monoid acting continuously on
a $`T_1` linearly topologized topological module, two elements that agree modulo every
{lean}`Γ`-invariant open submodule are equal. -/
theorem IsLinearTopology.eq_of_forall_invariant_mkQ_eq [ContinuousAdd M] [T1Space M] {m m' : M}
    (h : ∀ V : Submodule R M, IsOpen (V : Set M) → (∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) →
      V.mkQ m = V.mkQ m') : m = m' := by
  rw [← sub_eq_zero]
  refine IsLinearTopology.eq_zero_of_forall_mem_of_isOpen (R := R) fun N hN ↦
    N.invariantCore_le Γ ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
    h _ (N.isOpen_invariantCore Γ hN) (fun γ _ hx ↦ Submodule.smul_mem_invariantCore γ hx),
    sub_self]

end LinearTopology

namespace IsCompactModule

variable {R M : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] {V : Submodule R M} (hM : IsCompactModule R M)
include hM

/-- Every invariant open submodule of a compact module admits an open normal subgroup of {lean}`Γ`
acting trivially on the quotient. -/
theorem exists_le_ker_quotientToModuleEnd {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [DistribMulAction Γ M] [SMulCommClass Γ R M] [ContinuousSMul Γ M]
    (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) (hVo : IsOpen (V : Set M)) :
    ∃ U : OpenNormalSubgroup Γ, U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker :=
  have := hM.compactSpace
  have := hM.isTopologicalAddGroup
  ⟨Submodule.quotientActionKernel hV hVo, (Submodule.quotientActionKernel_toSubgroup hV hVo).le⟩

/-- *Separation by the invariant open submodules*, for a compact module over a compact ring: two
elements that agree modulo every {lean}`Γ`-invariant open submodule are equal. -/
theorem eq_of_forall_invariant_mkQ_eq [CompactSpace R] (Γ : Type*) [Monoid Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    [ContinuousSMul Γ M] {m m' : M}
    (h : ∀ V : Submodule R M, IsOpen (V : Set M) → (∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) →
      V.mkQ m = V.mkQ m') : m = m' :=
  have := hM.isTopologicalAddGroup
  have := hM.t2Space
  have := hM.isLinearTopology
  IsLinearTopology.eq_of_forall_invariant_mkQ_eq Γ h

end IsCompactModule

end TauCeti
