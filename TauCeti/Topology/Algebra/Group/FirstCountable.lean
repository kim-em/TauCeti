/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Bases
import scripts.DocRoles

set_option doc.verso true

/-!
# A group with countably generated neighbourhoods of the identity is first countable

{name}`FirstCountableTopology` asks every point's neighbourhood filter to be countably generated. In
a group whose left translations are continuous it is enough to ask it at the identity: left
translation by $`a` is then a homeomorphism, so $`\mathcal{N} a` is the image of $`\mathcal{N} 1`
under it, and the image of a countably generated filter is countably generated.

This matters because countable generation at the identity is what the _proofs_ in this area assume —
Henkel's open mapping theorem and
{name (scope := "TauCeti.Topology.Algebra.Nonarchimedean.FirstCountable")}`NonarchimedeanAddGroup.exists_antitone_basis_openAddSubgroup`
both state it that way — whereas {name}`FirstCountableTopology` is the class *Mathlib's own
instances are keyed on*. Without the bridge the two do not meet. For a countable index type
$`\iota`, countable generation of $`\mathcal{N} (0 : \iota \to G)` is a mathematical _consequence_
of countable generation at $`0` in $`G` — but it does not *synthesize*: $`\mathcal{N}` on a Pi type
is not syntactically a {name}`Filter.pi`, so {name}`Filter.pi.isCountablyGenerated` never fires on
the goal as stated. The obstruction there is purely one of instance search. With this instance that
product, and the subtype and additive-quotient forms, all resolve.

Countability of the index set is a real hypothesis there and not merely a syntactic one: an
uncountable product of nontrivial groups is not first countable at all, which is why Mathlib's Pi
instance carries {forward_lean}`[Countable ι]`.

Mathlib's own route into the class for groups runs through the uniformity —
{name (scope := "Mathlib.Topology.Algebra.IsUniformGroup.Defs")}`IsUniformGroup.uniformity_countably_generated`
derives countable generation of $`\mathcal{U}(G)` from the instance hypothesis that
$`\mathcal{N}(1)` in $`G` is countably generated, and
{name (scope := "Mathlib.Topology.UniformSpace.Cauchy")}`UniformSpace.firstCountableTopology`
turns that into the class. That route is a theorem rather than an instance and needs a
{name (scope := "Mathlib.Topology.UniformSpace.Defs")}`UniformSpace`
structure on $`G`; the instance below covers a plain topological group and makes the synthesis
automatic. {module}`Mathlib.Topology.Bases` carries a standing "more fine grained instances for
{name}`FirstCountableTopology`" note where this would sit.

## Main results

* {forward (full := TauCeti.ContinuousConstSMul.toFirstCountableTopology)}`ContinuousConstSMul.toFirstCountableTopology`,
  with its additive form
  {forward (full := TauCeti.ContinuousConstVAdd.toFirstCountableTopology)}`ContinuousConstVAdd.toFirstCountableTopology`.
* {forward}`Subgroup.instFirstCountableTopology`, with its additive form
  {forward}`AddSubgroup.instFirstCountableTopology`: a subgroup of a first-countable group is first
  countable.
-/

namespace TauCeti

open Filter Topology

public section

/-- *A group whose identity has countably generated neighbourhoods is first countable.* Left
translation by $`a` is a homeomorphism carrying {lean}`𝓝 1` to $`\mathcal{N} a`, and
{name}`Filter.map` preserves countable generation.

Only the identity is assumed, because that is the form the surrounding theory states — see the
module docstring. Only continuity of left translations is needed ({lean}`ContinuousConstSMul G G`,
which
{name (scope := "Mathlib.Topology.Algebra.Monoid.Defs")}`SeparatelyContinuousMul`
and hence
{name (scope := "Mathlib.Topology.Algebra.Monoid.Defs")}`ContinuousMul`
on $`G` provide); neither continuity of right translations nor continuity of inversion is used. -/
@[to_additive ContinuousConstVAdd.toFirstCountableTopology]
-- see Note [lower instance priority]
instance (priority := 100) ContinuousConstSMul.toFirstCountableTopology {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousConstSMul G G] [(𝓝 (1 : G)).IsCountablyGenerated] :
    FirstCountableTopology G :=
  ⟨fun a ↦ by
    rw [← mul_one a, ← smul_eq_mul, nhds_smul, ← Filter.map_smul]
    infer_instance⟩

end

end TauCeti

public section

/-- *A subgroup of a first-countable group is first countable* in the subspace topology, since first
countability passes to subspaces. Mathlib's
{name (full := TopologicalSpace.Subtype.firstCountableTopology)}`Subtype.firstCountableTopology` is
stated for coercions of sets and is not found by instance search for the coercion of a subgroup, so
this records the subgroup form. -/
@[to_additive
  /-- An additive subgroup of a first-countable additive group is first countable in the subspace
  topology. -/]
instance Subgroup.instFirstCountableTopology {G : Type*} [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] (H : Subgroup G) : FirstCountableTopology H :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

end
