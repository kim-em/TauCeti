/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.SubmodulesBasis
public import TauCeti.Topology.Algebra.Ring.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\varpi^n \cdot M_0` submodules basis, and the $`A`-module topology it induces

Let $`A` be a Tate ring, $`A_0` a ring of definition, $`\varpi \in A_0` a pseudouniformiser, and
$`M_0` an $`A_0`-submodule of an $`A`-module $`M` with $`A \cdot M_0 = M`. This file exhibits the
family $`\varpi^n \cdot M_0` as a {name}`SubmodulesBasis`, which is Mathlib's machinery for turning
such a family into a topology; {name}`SubmodulesBasis.topology` and
{name}`SubmodulesBasis.nonarchimedean` then apply.

The result that the family is a neighbourhood basis at $`0` says nothing about $`\varpi`: it is
proved for an arbitrary {name}`SubmodulesBasis` in
{module}`TauCeti.Topology.Algebra.Nonarchimedean.SubmodulesBasis`, and
{forward (full := TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero_pow_smul)}`hasBasis_nhds_zero_pow_smul`
specializes it to this family. The abstract result that mutually cofinal families induce the same
topology is {name}`SubmodulesBasis.topology_eq_iff`;
{forward (full := TauCeti.Huber.PairOfDefinition.submodulesBasis_pow_smul_topology_eq)}`submodulesBasis_pow_smul_topology_eq`
combines it with the lattice- and pseudouniformiser-cofinality lemmas for open subrings.

*Two of Proposition 6.18(1)'s clauses are established for the induced topology* — that it is an
$`A`-module topology
({forward (full := TauCeti.Huber.PairOfDefinition.powSmulModuleFilterBasis)}`powSmulModuleFilterBasis`,
since {name}`SubmodulesBasis.toModuleFilterBasis` gives only an $`A_0`-module one) and that it is
first countable at $`0`
({forward (full := TauCeti.Huber.PairOfDefinition.isCountablyGenerated_nhds_zero)}`isCountablyGenerated_nhds_zero`).

*Completeness and uniqueness are not.* 6.18(1) asserts the topology is the _unique_ complete
first-countable $`A`-module topology on a finitely generated module; neither half is proved below,
so this is a construction of that topology's neighbourhood basis together with three of its
properties, not an identification with the topology 6.18(1) characterises. What _is_ proved is the
weaker statement that the construction does not depend on the lattice or the pseudouniformiser it
starts from
({forward (full := TauCeti.Huber.PairOfDefinition.submodulesBasis_pow_smul_topology_eq)}`submodulesBasis_pow_smul_topology_eq`):
two finitely generated lattices spanning $`M`, and two pseudouniformisers lying in the fixed ring of
definition, give the same topology. That is well-definedness of Remark 6.19's recipe in those two
choices, for a fixed ring of definition $`A_0`: the remark chooses $`A_0` as well, and independence
of that choice is not proved here. Nor is it 6.18(1)'s uniqueness, which quantifies over topologies
never presented by a lattice at all.

*The hypotheses are weaker than Wedhorn's.* Remark 6.19 assumes $`A` noetherian and $`M_0` finitely
generated. The basis and topology declarations use neither — only $`A \cdot M_0 = M`. The absorption
and cofinality lemmas in {module}`TauCeti.Topology.Algebra.Ring.Subring` work over any open subring
and need only separately continuous multiplication on $`A`. Their finite-generation hypotheses enter
when one exponent must serve a whole submodule. The topology comparison here uses both spanning and
finite generation for both lattices. $`A` noetherian is used nowhere.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.submodulesBasis_pow_smul`: the family is a
  {name}`SubmodulesBasis`.
* {forward}`TauCeti.Huber.PairOfDefinition.powSmulModuleFilterBasis`: the same family as a filter
  basis for scalars from $`A`, not just from $`A_0` — Proposition 6.18(1)'s $`A`-module clause.
* {forward}`TauCeti.Huber.PairOfDefinition.submodulesBasis_pow_smul_topology_eq_of_isPseudoUniformizer`:
  changing the pseudouniformiser does not change the topology induced by a fixed spanning lattice.
* {forward}`TauCeti.Huber.PairOfDefinition.submodulesBasis_pow_smul_topology_eq`: two finitely
  generated lattices spanning $`M` over $`A`, filtered by two pseudouniformisers, induce the _same_
  topology — Remark 6.19's recipe is well defined in these choices, for a fixed $`A_0`.
* {forward}`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero_pow_smul`: the family, ℕ-indexed, is a
  neighbourhood basis at $`0` for the induced topology.
* {forward}`TauCeti.Huber.PairOfDefinition.isCountablyGenerated_nhds_zero`: the induced topology has
  a countable fundamental system of neighbourhoods of $`0` — 6.18(1)'s first-countability clause.

The elementary facts about $`r^n \cdot M_0` over an arbitrary subring — antitonicity, absorption of
further powers, and the ambient-scalar bridge — carry no Huber content and live in
{module}`TauCeti.Algebra.Module.Submodule.Pointwise`.

## Implementation notes

The neighbourhoods are $`A_0`-submodules, not $`A`-submodules, so {name}`SubmodulesBasis` is
instantiated at $`R` set to {name}`TauCeti.Huber.PairOfDefinition.ringOfDefinition` of $`P`: $`M`
carries its $`A_0`-module structure by restriction of scalars along $`A_0 \to A`, which typeclass
inference supplies unaided.

The family is written out as $`\varpi^n \cdot M_0` rather than wrapped in a definition of its own:
Mathlib's pointwise action on submodules already _is_ that operation, and
{module}`TauCeti.Algebra.Module.Submodule.Pointwise` supplies the facts about it.

The family is $`\varpi^n \cdot M_0` rather than $`I^n \cdot M_0` for the ideal of definition $`I`.
That is Wedhorn's own indexing. The topology constructions consume the pseudouniformiser's
neighbourhood basis, {name}`TauCeti.Huber.IsPseudoUniformizer.hasBasis_nhds_zero`; the absorption
lemmas need only topological nilpotence and the openness of the ring of definition. This is a choice
of presentation and not a constraint — nothing here shows an $`I`-indexed family would fail.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 6.18 and
  Remark 6.19.
-/

public section

open Filter
open scoped Topology Pointwise

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {M : Type*} [AddCommGroup M] [Module A M]


/-- *The {name (full := SubmodulesBasis.smul)}`smul` half of {name}`SubmodulesBasis`*: every scalar
close enough to $`0` in $`A_0` carries a given {lean}`m` into $`\varpi^n \cdot M_0`.

{lean}`m` is carried into {lean}`M₀` by $`\varpi^k` for some $`k`
({name}`Subring.exists_pow_smul_mem`), and $`\varpi^{n+k} A_0` is a neighbourhood of $`0`; the two
combine by arithmetic inside $`A_0`. -/
theorem eventually_smul_mem_pow_smul (P : PairOfDefinition A) {s : A} (hs : IsPseudoUniformizer s)
    (hs0 : s ∈ P.ringOfDefinition) (M₀ : Submodule P.ringOfDefinition M) {m : M}
    (hm : m ∈ Submodule.span A (M₀ : Set M)) (n : ℕ) :
    ∀ᶠ a in 𝓝 (0 : P.ringOfDefinition), a • m ∈ (⟨s, hs0⟩ : P.ringOfDefinition) ^ n • M₀ := by
  obtain ⟨k, hk⟩ := P.ringOfDefinition.exists_pow_smul_mem P.isOpen_ringOfDefinition
    hs.isTopologicallyNilpotent M₀ hm
  have hnhd : ∀ᶠ a : P.ringOfDefinition in 𝓝 0,
      (a : A) ∈ (s ^ (n + k)) • (P.ringOfDefinition : Set A) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (by simpa using (hs.hasBasis_nhds_zero P).mem_of_mem (i := n + k) trivial)
  filter_upwards [hnhd] with a ha
  obtain ⟨b, hb, hab⟩ := ha
  -- `a` is an `A₀`-scalar while the shared lemma speaks the ambient `A`; the two actions on `M`
  -- agree because the `A₀`-action is restriction of scalars along `A₀ → A`.
  rw [Subring.smul_def]
  exact M₀.smul_mem_pow_smul hs0 hb hab hk

/-- *The $`\varpi^n \cdot M_0` family is a {name}`SubmodulesBasis`*, for a pseudouniformiser
$`\varpi` in a ring of definition $`A_0` and an $`A_0`-submodule {lean}`M₀` spanning {lean}`M` over
{lean}`A`.

{name}`SubmodulesBasis.topology` then makes {lean}`M` a topological $`A_0`-module for which this
family is a neighbourhood basis of $`0`, and {name}`SubmodulesBasis.nonarchimedean` makes it a
nonarchimedean additive group.

This is the basis half of Wedhorn's Remark 6.19. He states it for {lean}`A` noetherian and
{lean}`M₀` finitely generated, and identifies the resulting topology with the one of his Proposition
6.18(1); neither hypothesis is used here, and no such identification is proved here. -/
theorem submodulesBasis_pow_smul (P : PairOfDefinition A) {s : A} (hs : IsPseudoUniformizer s)
    (hs0 : s ∈ P.ringOfDefinition) (M₀ : Submodule P.ringOfDefinition M)
    (hspan : Submodule.span A (M₀ : Set M) = ⊤) :
    SubmodulesBasis ((⟨s, hs0⟩ : P.ringOfDefinition) ^ · • M₀) where
  inter i j :=
    ⟨max i j, le_inf (M₀.pow_smul_antitone (le_max_left i j))
      (M₀.pow_smul_antitone (le_max_right i j))⟩
  smul _ i := P.eventually_smul_mem_pow_smul hs hs0 M₀ (hspan ▸ Submodule.mem_top) i

/-- *The A-module filter basis.* {name}`SubmodulesBasis.toModuleFilterBasis` only ever produces a
filter basis over $`A_0`; Wedhorn's Proposition 6.18(1) is about an {lean}`A`-module topology, so
the three {name}`ModuleFilterBasis` axioms are re-established with scalars from {lean}`A`. -/
def powSmulModuleFilterBasis (P : PairOfDefinition A) {s : A} (hs : IsPseudoUniformizer s)
    (hs0 : s ∈ P.ringOfDefinition) (M₀ : Submodule P.ringOfDefinition M)
    (hspan : Submodule.span A (M₀ : Set M) = ⊤) : ModuleFilterBasis A M where
  __ := (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).toModuleFilterBasis.toAddGroupFilterBasis
  smul' := by
    -- `V = A₀` works because each `ϖⁿ • M₀` is an `A₀`-submodule; Mathlib's `A₀`-level
    -- construction can take `V = univ` for the same reason one level down.
    rintro _ ⟨n, rfl⟩
    refine ⟨(P.ringOfDefinition : Set A),
      P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem, _, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, m, hm, rfl⟩
    exact ((⟨s, hs0⟩ : P.ringOfDefinition) ^ n • M₀).smul_mem ⟨a, ha⟩ hm
  smul_left' := by
    rintro a _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
      hs.isTopologicallyNilpotent (P.isOpen_ringOfDefinition.mem_nhds (zero_mem _)) a
    rw [mul_comm] at hk
    refine ⟨_, ⟨n + k, rfl⟩, fun x hx ↦ ?_⟩
    simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨(⟨s ^ k * a, hk⟩ : P.ringOfDefinition) • y, M₀.smul_mem _ hy, ?_⟩
    -- Both sides scale `y`; `Subring.smul_def` puts the `A₀`-scalars into `A` so that the two
    -- can be compared there.
    simp only [Subring.smul_def]
    rw [smul_smul, smul_smul]
    congr 1
    push_cast
    rw [pow_add]; ring
  smul_right' := by
    rintro m _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := P.ringOfDefinition.exists_pow_smul_mem P.isOpen_ringOfDefinition
      hs.isTopologicallyNilpotent M₀
      (hspan ▸ Submodule.mem_top)
    filter_upwards [(hs.hasBasis_nhds_zero P).mem_of_mem (i := n + k) trivial] with c hc
    obtain ⟨b, hb, hcb⟩ := hc
    rw [SetLike.mem_coe]
    exact M₀.smul_mem_pow_smul hs0 hb hcb hk

/-- *Membership in the filter basis is the $`\varpi^n \cdot M_0` family*, in normal form, so a
consumer never unfolds {name}`TauCeti.Huber.PairOfDefinition.powSmulModuleFilterBasis`. -/
@[simp]
theorem mem_powSmulModuleFilterBasis (P : PairOfDefinition A) {s : A}
    (hs : IsPseudoUniformizer s) (hs0 : s ∈ P.ringOfDefinition)
    (M₀ : Submodule P.ringOfDefinition M) (hspan : Submodule.span A (M₀ : Set M) = ⊤)
    {U : Set M} :
    U ∈ (P.powSmulModuleFilterBasis hs hs0 M₀ hspan).toFilterBasis ↔
      ∃ n : ℕ, U = ((⟨s, hs0⟩ : P.ringOfDefinition) ^ n • M₀ : Submodule _ M) :=
  (Iff.rfl)

/-- *The {lean}`A`-module topology is the $`A_0`-level one.* Widening the scalars from $`A_0` to
{lean}`A` re-establishes the {name}`ModuleFilterBasis` axioms but leaves the underlying
{name}`AddGroupFilterBasis` untouched, hence the topology too. This is what lets a consumer
transport {name}`SubmodulesBasis.nonarchimedean` and the rest of the $`A_0`-level API across. -/
@[simp]
theorem powSmulModuleFilterBasis_topology (P : PairOfDefinition A) {s : A}
    (hs : IsPseudoUniformizer s) (hs0 : s ∈ P.ringOfDefinition)
    (M₀ : Submodule P.ringOfDefinition M) (hspan : Submodule.span A (M₀ : Set M) = ⊤) :
    (P.powSmulModuleFilterBasis hs hs0 M₀ hspan).topology
      = (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).topology :=
  (rfl)

/-- *The $`\varpi^n \cdot M_0` family is a neighbourhood basis at $`0`, indexed by $`\mathbb{N}`.* A
set is a neighbourhood of $`0` for the topology {lean}`M₀` induces exactly when it contains
$`\varpi^n \cdot M_0` for some $`n`.

This is {name}`SubmodulesBasis.hasBasis_nhds_zero` at this family; nothing about $`\varpi`,
{lean}`M₀` or the Huber data enters. Stated for the {name}`SubmodulesBasis` topology;
{name}`TauCeti.Huber.PairOfDefinition.powSmulModuleFilterBasis_topology` identifies that with the
{lean}`A`-module one. -/
theorem hasBasis_nhds_zero_pow_smul (P : PairOfDefinition A) {s : A}
    (hs : IsPseudoUniformizer s) (hs0 : s ∈ P.ringOfDefinition)
    (M₀ : Submodule P.ringOfDefinition M) (hspan : Submodule.span A (M₀ : Set M) = ⊤) :
    (@nhds M (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).topology 0).HasBasis
      (fun _ : ℕ ↦ True) fun n ↦ ((⟨s, hs0⟩ : P.ringOfDefinition) ^ n • M₀ : Set M) :=
  (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).hasBasis_nhds_zero

/-- *The topology has a countable fundamental system of neighbourhoods of $`0`*, namely the
$`\mathbb{N}`-indexed family $`\varpi^n \cdot M_0`. This is the first-countability clause of
Proposition 6.18(1).

Stated for the {name}`SubmodulesBasis` topology, as the two neighbourhood facts above are;
{name}`TauCeti.Huber.PairOfDefinition.powSmulModuleFilterBasis_topology` identifies that with the
{lean}`A`-module topology Proposition 6.18(1) is about. -/
theorem isCountablyGenerated_nhds_zero (P : PairOfDefinition A) {s : A}
    (hs : IsPseudoUniformizer s) (hs0 : s ∈ P.ringOfDefinition)
    (M₀ : Submodule P.ringOfDefinition M) (hspan : Submodule.span A (M₀ : Set M) = ⊤) :
    (@nhds M (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).topology 0).IsCountablyGenerated :=
  (P.hasBasis_nhds_zero_pow_smul hs hs0 M₀ hspan).isCountablyGenerated

/-- *Changing the pseudouniformiser does not change the induced topology.* This is the direct
topological form of
{name}`Subring.exists_pow_smul_le_pow_smul_of_isUnit`; unlike the
comparison of two lattices, it requires no finite-generation hypothesis. -/
theorem submodulesBasis_pow_smul_topology_eq_of_isPseudoUniformizer (P : PairOfDefinition A)
    {s t : A} (hs : IsPseudoUniformizer s) (ht : IsPseudoUniformizer t)
    (hs0 : s ∈ P.ringOfDefinition) (ht0 : t ∈ P.ringOfDefinition)
    (M₀ : Submodule P.ringOfDefinition M) (hspan : Submodule.span A (M₀ : Set M) = ⊤) :
    (P.submodulesBasis_pow_smul hs hs0 M₀ hspan).topology
      = (P.submodulesBasis_pow_smul ht ht0 M₀ hspan).topology :=
  ((P.submodulesBasis_pow_smul hs hs0 M₀ hspan).topology_eq_iff
    (P.submodulesBasis_pow_smul ht ht0 M₀ hspan)).2
    ⟨fun n ↦ (P.ringOfDefinition.exists_pow_smul_le_pow_smul_of_isUnit P.isOpen_ringOfDefinition
      ht.isUnit hs.isTopologicallyNilpotent ht0 hs0 M₀ n).imp fun _ ↦ SetLike.coe_subset_coe.2,
    fun n ↦ (P.ringOfDefinition.exists_pow_smul_le_pow_smul_of_isUnit P.isOpen_ringOfDefinition
      hs.isUnit ht.isTopologicallyNilpotent hs0 ht0 M₀ n).imp fun _ ↦ SetLike.coe_subset_coe.2⟩

/-- *The induced topology does not depend on the lattice or the pseudouniformiser.* Two finitely
generated $`A_0`-submodules that each span {lean}`M` over {lean}`A`, filtered by any two
pseudouniformisers in $`A_0`, induce the same topology.

This is what makes Remark 6.19 well posed in its lattice. The remark says to _choose_ a finitely
generated {lean}`M₀` with $`A \cdot M_0 = M` and then describes the topology by the family
$`\varpi^n \cdot M_0`; for that description to name a topology at all, neither the lattice nor the
pseudouniformiser may matter. The ring of definition {lean}`P` is still fixed on both sides here, so
independence of that remaining choice — which Remark 6.19 makes as well — is not proved.

Finite generation is required of both lattices. Nothing else is: each already spans {lean}`M`, so no
containment hypothesis between them is needed.

Proposition 6.18(1) asserts something strictly stronger — uniqueness among _all_ complete
first-countable {lean}`A`-module topologies, including those given by no lattice — which is not
proved here. -/
theorem submodulesBasis_pow_smul_topology_eq (P : PairOfDefinition A) {s t : A}
    (hs : IsPseudoUniformizer s) (ht : IsPseudoUniformizer t)
    (hs0 : s ∈ P.ringOfDefinition) (ht0 : t ∈ P.ringOfDefinition)
    (M₀ M₁ : Submodule P.ringOfDefinition M) (hspan₀ : Submodule.span A (M₀ : Set M) = ⊤)
    (hspan₁ : Submodule.span A (M₁ : Set M) = ⊤) (hfg₀ : M₀.FG) (hfg₁ : M₁.FG) :
    (P.submodulesBasis_pow_smul hs hs0 M₀ hspan₀).topology
      = (P.submodulesBasis_pow_smul ht ht0 M₁ hspan₁).topology := by
  refine ((P.submodulesBasis_pow_smul hs hs0 M₀ hspan₀).topology_eq_iff
    (P.submodulesBasis_pow_smul ht ht0 M₁ hspan₁)).2 ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨j, hj⟩ := P.ringOfDefinition.exists_pow_smul_le_pow_smul P.isOpen_ringOfDefinition
      ht.isTopologicallyNilpotent ht0 M₁ M₀
      (by rw [hspan₁]; exact fun _ _ ↦ Submodule.mem_top) hfg₀ n
    obtain ⟨k, hk⟩ :=
      P.ringOfDefinition.exists_pow_smul_le_pow_smul_of_isUnit P.isOpen_ringOfDefinition
        ht.isUnit hs.isTopologicallyNilpotent ht0 hs0 M₀ j
    exact ⟨k, SetLike.coe_subset_coe.2 (hk.trans hj)⟩
  · obtain ⟨j, hj⟩ := P.ringOfDefinition.exists_pow_smul_le_pow_smul P.isOpen_ringOfDefinition
      hs.isTopologicallyNilpotent hs0 M₀ M₁
      (by rw [hspan₀]; exact fun _ _ ↦ Submodule.mem_top) hfg₁ n
    obtain ⟨k, hk⟩ :=
      P.ringOfDefinition.exists_pow_smul_le_pow_smul_of_isUnit P.isOpen_ringOfDefinition
        hs.isUnit ht.isTopologicallyNilpotent hs0 ht0 M₁ j
    exact ⟨k, SetLike.coe_subset_coe.2 (hk.trans hj)⟩

end TauCeti.Huber.PairOfDefinition
