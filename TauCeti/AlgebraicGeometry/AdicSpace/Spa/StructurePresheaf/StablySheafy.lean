/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

import TauCeti.RingTheory.Huber.LocalizationTopology.WeightedEvaluation
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Permanence of stable sheafiness under topological finite type and rational localisation

If $`A` is a stably sheafy Huber ring ({name}`TauCeti.Huber.IsStablySheafyRing`) and $`\varphi` from
$`A` to $`B` is a ring homomorphism topologically of finite type
({name}`TauCeti.Huber.IsTopologicallyFiniteType`) into a Huber ring $`B`, then $`B` is again stably
sheafy: the induced homomorphism on completions from $`\hat{A}` to $`\hat{B}` is topologically of
finite type by composition and right-cancellation along the dense completion maps from $`A` to
$`\hat{A}` and from $`B` to $`\hat{B}`
({name (full := TauCeti.Huber.IsTopologicallyFiniteType.completion_mapRingHom)}`IsTopologicallyFiniteType.completion_mapRingHom`),
so any complete Hausdorff Huber ring topologically of finite type over $`\hat{B}` is topologically
of finite type over {forward_lean}`Â`
({name (full := TauCeti.Huber.IsTopologicallyFiniteType.comp)}`IsTopologicallyFiniteType.comp`) and
therefore sheafy (Wedhorn, Proposition 6.33 and Definition 8.26).

In particular, since the structure map from $`A` to $`A\langle T/s\rangle` of a rational
localisation (for $`T \cup \{s\}` spanning an open ideal) is topologically of finite type
({name}`TauCeti.Huber.PairOfDefinition.isTopologicallyFiniteType_toCompletionLoc`), every completed
rational localisation $`A\langle T/s\rangle` of a stably sheafy Huber ring is stably sheafy. Neither
completeness nor Hausdorffness of $`A` is required.

## Main results

* {forward}`TauCeti.Huber.IsStablySheafyRing.of_isTopologicallyFiniteType`: stable sheafiness
  ascends along ring homomorphisms topologically of finite type between Huber rings.
* {forward}`TauCeti.Huber.PairOfDefinition.isStablySheafyRing_completion_locTopology`: completed
  rational localisations $`A\langle T/s\rangle` of a stably sheafy Huber ring are stably sheafy.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition 6.33,
  Definition 8.26, and Remark 8.27.
-/

public section

open UniformSpace

namespace TauCeti.Huber

universe u v w

/-- *Stable sheafiness ascends along homomorphisms topologically of finite type* (Wedhorn,
Proposition 6.33(1) and Definition 8.26): if {lean}`A` is stably sheafy and {lean}`φ : A →+* B` is
topologically of finite type into a Huber ring {lean}`B`, then {lean}`B` is stably sheafy. Neither
completeness nor Hausdorffness of {lean}`A` or {lean}`B` is required, and the test universe $`v` is
preserved unchanged. -/
theorem IsStablySheafyRing.of_isTopologicallyFiniteType
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsHuberRing A]
    {B : Type w} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B]
    {φ : A →+* B} (hφ : IsTopologicallyFiniteType φ) (hA : IsStablySheafyRing.{u, v} A) :
    IsStablySheafyRing.{w, v} B :=
  isStablySheafyRing_iff.mpr fun C _ _ _ _ _ _ _ ψ hψ ↦
    isStablySheafyRing_iff.mp hA C (ψ.comp (Completion.mapRingHom φ hφ.continuous))
      (hψ.comp hφ.completion_mapRingHom)

/-- *Rational localisation preserves stable sheafiness* (Wedhorn, Remark 8.27): if {lean}`A` is a
stably sheafy Huber ring and $`T \cup \{s\}` spans an open ideal of {lean}`A`, then the completed
rational localisation $`A\langle T/s\rangle` is stably sheafy, regardless of the pair of definition
{lean}`P` used to form its topology and without completeness or Hausdorffness hypotheses on
{lean}`A`. -/
theorem PairOfDefinition.isStablySheafyRing_completion_locTopology
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsHuberRing A] (P : PairOfDefinition A) {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (insert s (T : Set A)) : Set A))
    (S : Type w) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) (hA : IsStablySheafyRing.{u, v} A) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P.isHuberRing_completion_locTopology T s S hden
    IsStablySheafyRing.{w, v} (Completion S) :=
  letI := P.locUniformSpace T s S hden
  letI := P.isUniformAddGroup_locUniformSpace T s S hden
  letI := P.isTopologicalRing_locUniformSpace T s S hden
  letI := P.isHuberRing_completion_locTopology T s S hden
  hA.of_isTopologicallyFiniteType (P.isTopologicallyFiniteType_toCompletionLoc T s S hden hT)

end TauCeti.Huber

end
