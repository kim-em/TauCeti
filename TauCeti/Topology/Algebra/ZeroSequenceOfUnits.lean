/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Topology.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero sequences of units

Henkel's open mapping theorem is stated for a topological ring carrying a *zero sequence of
units*: a sequence of units converging to zero. This file isolates that hypothesis and proves the
absorption property it exists for — every element is carried into every neighbourhood of zero by
some term of the sequence, so the dilates of a neighbourhood cover the space acted on.

The class carries no continuity, and this file assumes no continuity _instance_ either, so each
result below takes an explicit
$`\mathit{hc} : \operatorname{ContinuousAt}((a : A) \mapsto a \cdot x,\ 0)` — continuity of the
scalar action in the scalar alone, at zero, for the vector in question. Without it the statements
are false for a monoid with an arbitrary topology. $`\operatorname{ContinuousSMul}(A, M)` would do
but is joint continuity, strictly more than these proofs use.

Nothing here is Huber-specific, or even ring-specific: $`A` needs only {forward_lean}`[Monoid A]`,
{forward_lean}`[Zero A]`, and {forward_lean}`[TopologicalSpace A]`. No compatibility between zero
and multiplication is required. The basic absorption step needs no multiplication on $`A` at all,
nor a sequence of units. The results act on a topological space $`M` with {forward_lean}`[Zero M]`
and scalar multiplication by $`A`. No additive structure on $`M` is required, so $`M` is not assumed
to be a module.

How much scalar multiplication is needed splits the file in two. The two pointwise absorption
results ask for {forward_lean}`[SMul A M]` and $`h_0 : (0 : A) \cdot x = 0` at the given vector. The
covering theorem requires an instance of {name}`MulAction` of $`A` on $`M` and
$`h_0 : \forall x : M,\ (0 : A) \cdot x = 0`. Neither requires scalar multiplication to preserve
zero in the vector argument.

That is the form Henkel's theorem needs, since his Baire argument covers the _domain_ of the map
rather than the base ring; taking $`M = A` recovers the ring statements. The bridge to Huber
theory — that the powers of a pseudouniformiser are such a sequence, so a Tate ring qualifies —
is in {module -checked}`TauCeti.RingTheory.Huber.ZeroSequenceOfUnits`.

The covering is the point, and it must be *countable*. Henkel's proof applies a Baire argument to
the sets $`u_n^{-1} \cdot U` indexed by $`n : \mathbb{N}`; a cover indexed by all of $`A^x` would
exhaust $`M` just as well but could not start that argument. Both results are therefore stated for
an arbitrary zero sequence, so that a caller holding a concrete one — the powers of a
pseudouniformiser, say — keeps it rather than trading it for an opaque choice.

## Main definitions

* {forward}`TauCeti.HasZeroSequenceOfUnits`: the monoid admits a sequence of units tending to zero.

## Main results

All three carry the continuity hypothesis described above; the covering needs it at every vector,
the two pointwise results only at their own.

* {forward}`TauCeti.exists_smul_mem_of_tendsto_zero`: along any sequence in $`A` tending to zero,
  units or not, some term carries a given element of a space with {forward_lean}`[SMul A M]` and
  $`0 \cdot x = 0` into a neighbourhood of zero.
* {forward}`TauCeti.iUnion_inv_smul_eq_univ_of_tendsto_zero`: for a zero sequence of units $`u`, the
  dilates $`u_n^{-1} \cdot U` cover $`M`, indexed by $`\mathbb{N}`. This needs an instance of
  {name}`MulAction` of $`A` on $`M` and $`0 \cdot x = 0` for every vector.
* {forward}`TauCeti.HasZeroSequenceOfUnits.exists_unit_smul_mem`: the weaker unit-only form of
  absorption — it produces some $`v : A^x`, with no sequence and no term index. Being an absorption
  result it too needs only {forward_lean}`[SMul A M]` and $`0 \cdot x = 0` at the given vector.

The class also gives, with no action involved,
{forward}`TauCeti.HasZeroSequenceOfUnits.nhdsWithin_isUnit_neBot`: zero is a limit of units, the
hypothesis under which Mathlib's
{name (scope := "Mathlib.Topology.Algebra.Module.Basic")}`Submodule.eq_top_of_nonempty_interior'`
rules out proper submodules with nonempty interior. In a monoid with zero, the terms are
non-zero-divisors, so
{forward}`TauCeti.HasZeroSequenceOfUnits.frequently_mem_nonZeroDivisors_nhds_zero`:
non-zero-divisors accumulate at zero, the hypothesis of the identity principle
{name (scope := "TauCeti.RingTheory.PowerSeries.Entire.Eval")}`PowerSeries.IsEntire.eq_of_forall_evalAt_eq`.

## References

* L. Henkel, _An Open Mapping Theorem for rings which have a zero sequence of units_,
  [arXiv:1407.5647](https://arxiv.org/abs/1407.5647). The hypothesis formalised here, the
  terminology, and the results below are its setup.
-/

public section

open Filter Topology Pointwise

namespace TauCeti

section SMul

variable {A M : Type*} [Zero A] [TopologicalSpace A] [Zero M] [TopologicalSpace M] [SMul A M]
  {u : ℕ → A} (hu : Tendsto u atTop (𝓝 0))
include hu

/-- *Absorption.* Along any sequence in {lean}`A` tending to zero, every element of a space
{lean}`M` carrying a scalar multiplication by {lean}`A` satisfying $`0 \cdot x = 0` is carried into
every neighbourhood of zero by some term of the sequence.

The terms need not be units, and {lean}`A` needs no multiplication: this is the step of the covering
{forward}`iUnion_inv_smul_eq_univ_of_tendsto_zero` that does not invert anything. Stated for an
arbitrary sequence rather than a chosen one, so a caller holding a concrete sequence — the powers of
a pseudouniformiser, say — gets the conclusion for _that_ sequence.

The hypothesis {lean}`hc` requires continuity of $`a \mapsto a \cdot x` at $`0 : A`, with {lean}`x`
fixed. This is weaker than the joint continuity required by $`\operatorname{ContinuousSMul}(A, M)`.
When $`M = A`, the lemma
{name (scope := "Mathlib.Topology.Algebra.Monoid.Defs")}`continuous_mul_const`
applied to {lean}`x`, made pointwise by {name}`Continuous.continuousAt`, supplies this hypothesis
modulo {name}`smul_eq_mul`. -/
theorem exists_smul_mem_of_tendsto_zero (x : M) (h0 : (0 : A) • x = 0)
    (hc : ContinuousAt (fun a : A ↦ a • x) 0)
    {U : Set M} (hU : U ∈ 𝓝 (0 : M)) :
    ∃ n : ℕ, u n • x ∈ U :=
  ((hc.tendsto.comp hu).eventually_mem (h0 ▸ hU)).exists

end SMul

variable (A : Type*) [Monoid A] [Zero A] [TopologicalSpace A]

/-- There is a sequence of units converging to zero. For a ring, this is Henkel's hypothesis.

Only a monoid with a distinguished zero and a topology is needed to state the condition.

A discrete ring has none unless it is trivial, and that is the intended exclusion: the theorem
needs to shrink a neighbourhood by an invertible factor. -/
class HasZeroSequenceOfUnits : Prop where
  /-- Some sequence of units converges to zero. -/
  exists_tendsto : ∃ u : ℕ → Aˣ, Tendsto (fun n ↦ ((u n : A))) atTop (𝓝 0)

/-- The class unfolds to the existential it wraps. This is its {attr}`@[simp]` normal form; a proof
already holding the instance normally reaches the sequence through the field directly, as
{name}`HasZeroSequenceOfUnits.exists_tendsto` applied to the instance of
{lean}`HasZeroSequenceOfUnits A`. -/
@[simp]
theorem hasZeroSequenceOfUnits_iff :
    HasZeroSequenceOfUnits A ↔ ∃ u : ℕ → Aˣ, Tendsto (fun n ↦ ((u n : A))) atTop (𝓝 0) :=
  ⟨fun h ↦ h.exists_tendsto, fun h ↦ ⟨h⟩⟩

variable {A}

section Covering

variable {M : Type*} [Zero M] [TopologicalSpace M] [MulAction A M]
  {u : ℕ → Aˣ} (hu : Tendsto (fun n ↦ ((u n : A))) atTop (𝓝 0))
include hu

/-- *The countable covering Henkel's Baire argument runs on*: the dilates $`u_n^{-1} \cdot U` of a
neighbourhood of zero exhaust {lean}`M`. The index is $`\mathbb{N}`, which is what makes the cover
usable in a Baire argument — a cover by all of $`A^x` would exhaust {lean}`M` too but could not
start that argument. Henkel needs this for the _domain_ of the map, which is why {lean}`M` is not
just the base ring. -/
theorem iUnion_inv_smul_eq_univ_of_tendsto_zero
    (h0 : ∀ x : M, (0 : A) • x = 0)
    (hc : ∀ x : M, ContinuousAt (fun a : A ↦ a • x) 0) {U : Set M} (hU : U ∈ 𝓝 (0 : M)) :
    ⋃ n : ℕ, ((u n)⁻¹ : Aˣ) • U = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨n, hn⟩ := exists_smul_mem_of_tendsto_zero hu x (h0 x) (hc x) hU
  exact ⟨n, Set.mem_inv_smul_set_iff.mpr (by rwa [Units.smul_def])⟩

end Covering

namespace HasZeroSequenceOfUnits

variable {M : Type*} [Zero M] [TopologicalSpace M] [SMul A M]
  [HasZeroSequenceOfUnits A]

/-- Some unit of {lean}`A` carries a given element of {lean}`M` into a given neighbourhood of zero.

Deliberately not phrased with a sequence: quantifying over an unconstrained
$`u : \mathbb{N} \to A^x` would say no more than this, since a constant sequence witnesses it. The
sequence matters only for {name}`iUnion_inv_smul_eq_univ_of_tendsto_zero`, which is stated for a
given sequence carrying its own convergence hypothesis rather than restated at class level. -/
theorem exists_unit_smul_mem (x : M) (h0 : (0 : A) • x = 0)
    (hc : ContinuousAt (fun a : A ↦ a • x) 0) {U : Set M}
    (hU : U ∈ 𝓝 (0 : M)) : ∃ v : Aˣ, (v : A) • x ∈ U := by
  obtain ⟨u, hu⟩ := ‹HasZeroSequenceOfUnits A›.exists_tendsto
  obtain ⟨n, hn⟩ := exists_smul_mem_of_tendsto_zero hu x h0 hc hU
  exact ⟨u n, hn⟩

/-- *Zero is a limit of units.* The terms of a zero sequence of units lie in
{lean}`({x | IsUnit x} : Set A)` and converge to $`0`, so $`0` is in the closure of the units. This
is the form of the hypothesis taken by Mathlib's
{name (scope := "Mathlib.Topology.Algebra.Module.Basic")}`Submodule.eq_top_of_nonempty_interior'`,
and the analogue of
{name (scope := "Mathlib.Analysis.Normed.Field.Basic")}`NormedField.nhdsWithin_isUnit_neBot`. -/
instance nhdsWithin_isUnit_neBot : NeBot (𝓝[{x : A | IsUnit x}] 0) := by
  obtain ⟨u, hu⟩ := ‹HasZeroSequenceOfUnits A›.exists_tendsto
  exact mem_closure_iff_nhdsWithin_neBot.mp <|
    mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ (u n).isUnit)

/-- *Non-zero-divisors accumulate at zero.* In a monoid with zero, the terms of a zero sequence of
units are non-zero-divisors converging to $`0`. This is the hypothesis of the identity principle
{name (scope := "TauCeti.RingTheory.PowerSeries.Entire.Eval")}`PowerSeries.IsEntire.eq_of_forall_evalAt_eq`;
over a Tate normed ring the powers of a pseudo-uniformiser supply it. -/
theorem frequently_mem_nonZeroDivisors_nhds_zero {M₀ : Type*} [MonoidWithZero M₀]
    [TopologicalSpace M₀] [HasZeroSequenceOfUnits M₀] :
    ∃ᶠ x in 𝓝 (0 : M₀), x ∈ nonZeroDivisors M₀ := by
  obtain ⟨u, hu⟩ := ‹HasZeroSequenceOfUnits M₀›.exists_tendsto
  exact hu.frequently (.of_forall fun n ↦ (u n).isUnit.mem_nonZeroDivisors)

end HasZeroSequenceOfUnits

end TauCeti

end
