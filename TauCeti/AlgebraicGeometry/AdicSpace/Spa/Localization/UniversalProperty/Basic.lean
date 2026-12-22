/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Basic
public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The geometric universal property of a rational localisation

The coordinate ring $`A\langle T/s\rangle` of a rational subset has an _algebraic_ universal
property: a continuous $`\varphi : A \to B` into a complete $`B` extends across
$`\rho : A \to A\langle T/s\rangle` as soon as $`\varphi s` is a unit and every fraction
$`\varphi t / \varphi s` is power-bounded
({name}`TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_completion_locTopology`).
Wedhorn's Lemma 8.1 replaces those two algebraic conditions by a single _geometric_ one — that
$`\operatorname{Spa}(\varphi)` factors through the rational subset $`U = R(T/s)`. This file carries
that replacement out in two shapes: one with the unit $`\varphi s` kept as a hypothesis, for a
caller that has it in hand, and Wedhorn's own, in which the unit is _derived_ from the geometric
condition.

Wedhorn's proof has three steps, and all three are discharged here:

> As $`\operatorname{Spa}(\varphi)` factors through $`U`, we have
$`|\varphi(t)|_w \le |\varphi(s)|_w \ne 0` for all $`w \in \operatorname{Spa} B` and for > all
$`t \in T`. This implies $`\varphi(s) \in B^\times` by Proposition 7.52. Moreover, for
all $`w \in \operatorname{Spa} B` we > have $`|\varphi(t)/\varphi(s)|_w \le 1`. This implies
$`\varphi(t)/\varphi(s) \in B^+` by Proposition 7.52. Thus the claim > follows from the universal
property of $`A \to A\langle T/s\rangle`.

The step $`\varphi(s) \in B^\times` is Wedhorn's Proposition 7.52(2), which is on hand for a
henselian Huber pair, in particular a complete Hausdorff one, as
{name}`TauCeti.ValuationSpectrum.isUnit_iff_forall_mem_spa_notMem_supp`; the step
$`|\varphi(t)/\varphi(s)|_w \le 1` is
{name}`TauCeti.ValuationSpectrum.vle_one_of_comap_mem_rationalSubset`. The step from there to
$`\varphi(t)/\varphi(s) \in B^+` is Proposition 7.52(1), available for a ring of integral elements
as {name}`TauCeti.Huber.IsRingOfIntegralElements.mem_of_forall_vle_one`, which the assembly consumes
at its one use site. All three steps are therefore proved, and each asks of the target only what a
complete affinoid ring supplies.

The other half of Lemma 8.1, that
$`\operatorname{Spa}\rho : \operatorname{Spa} A\langle T/s\rangle \to \operatorname{Spa} A`
factors through $`U`, is already
{name}`TauCeti.ValuationSpectrum.spaComapLoc_mem_rationalSubset`; it is not repeated here. The
bundled Huber-pair universal property is in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair`.

## Main results

All three are in the {name}`TauCeti.ValuationSpectrum` namespace.

* {forward (full := TauCeti.ValuationSpectrum.isUnit_of_forall_comap_mem_rationalSubset)}`isUnit_of_forall_comap_mem_rationalSubset`:
  if every point of $`\operatorname{Spa}(B, B^+)` pulls back into
  $`R(T/s)`, the denominator becomes a unit in $`B`.
* {forward (full := TauCeti.ValuationSpectrum.existsUnique_continuous_ringHom_of_isUnit_of_forall_comap_mem_rationalSubset)}`existsUnique_continuous_ringHom_of_isUnit_of_forall_comap_mem_rationalSubset`:
  the geometric universal property — a continuous $`\varphi : A \to B` whose
  $`\operatorname{Spa}(\varphi)` factors through $`R(T/s)` and whose $`\varphi s` is a unit extends
  across $`A \to A\langle T/s\rangle` in exactly one continuous way.
* {forward (full := TauCeti.ValuationSpectrum.existsUnique_continuous_ringHom_of_forall_comap_mem_rationalSubset)}`existsUnique_continuous_ringHom_of_forall_comap_mem_rationalSubset`:
  *Wedhorn's Lemma 8.1* — the same, with the unit obtained from the geometric condition by step 1.

## The hypotheses on the target

Step 1 asks $`(B, B^+)` to be a henselian Huber pair ({name}`TauCeti.Huber.IsHenselian`). Wedhorn's
_complete affinoid rings_ are henselian by {name}`TauCeti.Huber.isHenselian_of_completeSpace`, so
this is free at the generality he states. Deriving the unit from an _open_ maximal ideal of $`B`
instead — the route of {name}`TauCeti.ValuationSpectrum.isUnit_of_forall_not_vle_zero` — is no
option for the targets §8 is about: by {name}`TauCeti.Huber.IsTateRing.isOpen_iff_eq_top` an ideal
of a Tate ring is open exactly when it is $`\top`, so a nonzero Tate ring has no open maximal ideal
at all, and the affinoid rings §8 works with are Tate in its principal case.

## What this file consumes

Wedhorn's Proposition 7.52(1) — that $`f \in B^+` as soon as $`|f(x)| \le 1` for all
$`x \in \operatorname{Spa} B` — is what turns the sub-unit bound on $`\varphi t / \varphi s` into
membership in $`B^+`. It is supplied, for a ring of integral elements, by
{name}`TauCeti.Huber.IsRingOfIntegralElements.mem_of_forall_vle_one`; its general form
{name}`TauCeti.ValuationSpectrum.mem_of_forall_vle_one` asks three things of the target:

* that $`B^+` is open in $`B` ({name}`IsOpen`),
* that $`B^+` is integrally closed in $`B` ({name}`IsIntegrallyClosedIn`),
* that $`B` is a Huber ring ({name}`TauCeti.Huber.IsHuberRing`).

The first two, together with $`B^+ \subseteq B^\circ`, are the three fields of
{name}`TauCeti.Huber.IsRingOfIntegralElements` for $`B^+`, so the assembly below asks for that one
bundled hypothesis rather than spelling them out; with {name}`TauCeti.Huber.IsHuberRing` on $`B`
they are exactly a Huber pair on $`B`, and a consumer holding a {name}`TauCeti.Huber.Pair` on
$`B` passes its {name}`TauCeti.Huber.Pair.isRingOfIntegralElements` field. The
{name}`TauCeti.Huber.IsHuberRing` hypothesis is not a restriction added to make the proof go
through: Wedhorn states Lemma 8.1 for a
continuous homomorphism into a _complete affinoid ring_, and an affinoid ring is a Huber pair.

Nonarchimedean-ness of $`B` is used throughout but is not assumed: with
{name}`TauCeti.Huber.IsHuberRing` already present,
{name}`TauCeti.Huber.IsHuberRing.toNonarchimedeanRing` derives it from {name}`IsTopologicalRing` on
$`B`. The target is therefore presented the same way as the source $`A` in the same signature — an
{name}`IsTopologicalRing` instance carrying the topology and an {name}`TauCeti.Huber.IsHuberRing`
instance (or a pair of definition) carrying the Huber structure.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Lemma 8.1, whose statement
  and three-step proof are quoted above, together with Propositions 7.18 and 7.52.

## Provenance

Developed here; nothing is ported. AINTLIB reaches the corresponding statement by a different
route — a height-one reduction pairing Wedhorn's Propositions 7.18 and 7.41 — which is not
followed.
-/

public section

open TauCeti.Localization

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A]

section Steps

variable {B : Type*} [CommRing B]

/-- *The denominator becomes a unit.* If every point of $`\operatorname{Spa}(B, B^+)` pulls back
into the rational subset $`R(T/s)`, then no point of $`\operatorname{Spa}(B, B^+)` vanishes on
{lean}`φ s`, so {lean}`φ s` is a unit by Wedhorn's Proposition 7.52(2).

This is the first step of Wedhorn's Lemma 8.1. The form of 7.52(2) it uses,
{name}`isUnit_iff_forall_mem_spa_notMem_supp`, asks the target to be a henselian Huber pair, as
Wedhorn's _complete affinoid ring_ is; completeness itself is not needed. -/
theorem isUnit_of_forall_comap_mem_rationalSubset [TopologicalSpace B] [IsTopologicalRing B]
    [Huber.IsHuberRing B] [Huber.IsHenselian B] {φ : A →+* B}
    {Aplus : Subring A} {Bplus : Subring B} (T : Finset A)
    (hB : Huber.IsRingOfIntegralElements Bplus) {s : A}
    (hfac : ∀ w ∈ spa Bplus, comap φ w ∈ rationalSubset Aplus T s) :
    IsUnit (φ s) := by
  refine (isUnit_iff_forall_mem_spa_notMem_supp Bplus hB (φ s)).mpr fun w hw hsupp ↦ ?_
  refine ((mem_rationalSubset_iff Aplus T s _).mp (hfac w hw)).2.2 ?_
  rw [comap_vle, map_zero]
  exact (mem_supp_iff w (φ s)).mp hsupp

end Steps

/-! # Lemma 8.1: the geometric universal property

The assembly. $`S` is an algebraic localisation of $`A` away from $`s` carrying the localisation
topology, so that $`A\langle T/s\rangle` is its separated completion, and the three {tactic}`letI`s
naming the uniformity and its two companions are the ones every statement about
$`A\langle T/s\rangle` carries. -/

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

/-- *The geometric universal property of $`A\langle T/s\rangle`, with {lean}`φ s` a unit*: a
continuous $`\varphi : A \to B` into a complete $`(B, B^+)` whose $`\operatorname{Spa}(\varphi)`
factors through the rational subset $`R(T/s)`, and for which {lean}`φ s` is a unit, extends across
the structure map $`\rho : A \to A\langle T/s\rangle` in exactly one continuous way.

Of the two algebraic conditions of
{name}`TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_completion_locTopology`, the
first is the hypothesis {lean}`hs`; the second is discharged from the geometric one: each fraction
$`\varphi t / \varphi s` is sub-unit at every point of $`\operatorname{Spa}(B, B^+)` by
{name}`vle_one_of_comap_mem_rationalSubset`, hence lies in $`B^+` and so is power-bounded.

The passage from "sub-unit at every point of $`\operatorname{Spa}(B, B^+)`" to "in $`B^+`" is
Wedhorn's Proposition 7.52(1), whose hypotheses on the target are openness of $`B^+`,
{lean}`[IsIntegrallyClosedIn Bplus B]` and {lean}`[IsHuberRing B]`; it is applied through
{name}`IsRingOfIntegralElements.mem_of_forall_vle_one`. The proof also uses
$`B^+ \subseteq B^\circ`. Those three conditions on $`B^+` are exactly the fields of
{name}`IsRingOfIntegralElements`, so they are carried by the single hypothesis {lean}`hB` rather
than spelled out one by one.

Asking {lean}`B` to be Huber is not a restriction added here: Wedhorn states Lemma 8.1 for a
continuous homomorphism into a _complete affinoid ring_, and an affinoid ring is a Huber pair.

The unit {lean}`φ s` is a hypothesis rather than something derived, so that a caller already holding
it need not go through step 1; {name}`isUnit_of_forall_comap_mem_rationalSubset` is that step, and
the corollary below is the two together, which is Wedhorn's own statement.

These are properties of the pair $`(B, B^+)` alone: they mention neither {lean}`φ` nor {lean}`T` nor
{lean}`s`. The per-morphism algebraic conditions of the universal property are replaced by the
single geometric condition {lean}`hfac`, at the cost of hypotheses on the target that are checked
once. -/
theorem existsUnique_continuous_ringHom_of_isUnit_of_forall_comap_mem_rationalSubset
    [IsTopologicalRing A]
    (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B] [CompleteSpace B] [T0Space B] (Bplus : Subring B)
    (hB : IsRingOfIntegralElements Bplus) {φ : A →+* B} (hφ : ContinuousAt φ 0)
    (hs : IsUnit (φ s))
    (hfac : ∀ w ∈ spa Bplus, comap φ w ∈ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ :=
  existsUnique_continuous_ringHom_completion_locTopology P T s S hden hφ hs fun _ ht ↦
    hB.isPowerBounded_of_mem <| hB.mem_of_forall_vle_one fun w hw ↦
      vle_one_of_comap_mem_rationalSubset hs (hfac w hw) ht

/-- *Wedhorn's Lemma 8.1.* The geometric universal property in the shape Wedhorn states it: the
unit {lean}`φ s` is not assumed but derived from the factorisation, which is step 1. -/
theorem existsUnique_continuous_ringHom_of_forall_comap_mem_rationalSubset [IsTopologicalRing A]
    (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B] [CompleteSpace B] [T0Space B] (Bplus : Subring B)
    (hB : IsRingOfIntegralElements Bplus) {φ : A →+* B} (hφ : ContinuousAt φ 0)
    (hfac : ∀ w ∈ spa Bplus, comap φ w ∈ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ :=
  existsUnique_continuous_ringHom_of_isUnit_of_forall_comap_mem_rationalSubset P Aplus T s S hden
    Bplus hB hφ (isUnit_of_forall_comap_mem_rationalSubset T hB hfac) hfac

end TauCeti.ValuationSpectrum
