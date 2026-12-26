/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.AdicRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete rank-one valuation bases

Formal models over a complete nonarchimedean field $`K` with a nontrivial rank-one absolute value
live over its valuation ring $`O = K^\circ`, equipped with a pseudouniformiser $`\varpi` (an element
with $`0 < |\varpi| < 1`) and the $`\varpi`-adic topology. This file bundles that standing data,
independently of the field, as the class {name}`TauCeti.Huber.IsCompleteRankOneBase` of $`O` and
$`\varpi`: the ring $`O` has Krull dimension one, $`\varpi` is nonzero and not a unit, the
topology of $`O` is the $`\varpi`-adic one, and $`O` is $`\varpi`-adically separated and complete.
That $`O` is a valuation ring and a domain is assumed separately where it is used. $`O` need not be
noetherian: it is noetherian exactly when $`K` is discretely valued, and
$`\mathcal{O}_{\mathbb{C}_p}` is the standard example where it is not.

The class does not mention the maximal ideal $`m_O` of $`O`. The $`\varpi`-adic topology is the
valuation topology, while the $`m_O`-adic topology can differ from it: for
$`\mathcal{O}_{\mathbb{C}_p}` one has $`m_O = m_O^2`, so the $`m_O`-adic topology has $`m_O` as its
smallest neighbourhood of zero and is not separated.

Separatedness is what makes $`\varpi` behave like a uniformiser for divisibility: in a
$`\varpi`-adically separated valuation ring every nonzero element divides a power of $`\varpi`
({name (scope := "TauCeti.RingTheory.Valuation.AdicSeparated")}`TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff`).
Consequently a module on which $`\varpi` acts injectively has no torsion at all
({name (scope := "TauCeti.RingTheory.Valuation.AdicSeparated")}`IsSMulRegular.of_isHausdorff`),
which is what identifies flatness over $`O` with the absence of $`\varpi`-torsion for the admissible
algebras of Bosch–Lütkebohmert. Both facts are proved in
{module -checked}`TauCeti.RingTheory.Valuation.AdicSeparated`.

## Main definitions

* {forward}`TauCeti.Huber.IsCompleteRankOneBase`: the standing data on a complete rank-one valuation
  base.

## Main results

* {forward}`TauCeti.Huber.IsCompleteRankOneBase.nonarchimedeanRing`: the base is a nonarchimedean
  topological ring.
* {forward}`TauCeti.Huber.IsCompleteRankOneBase.isAdicRing`: the base is an adic ring of finite
  ideal type, with ideal of definition $`(\varpi)`.

## References

* S. Bosch and W. Lütkebohmert, _Formal and rigid geometry. I. Rigid spaces_, Math. Ann. 295
  (1993), §1.
* B. Conrad, _Several approaches to non-archimedean geometry_, in _p-adic Geometry_ (Arizona
  Winter School 2007), §3.3.
-/

public section

namespace TauCeti.Huber

/-- The standing data on a *complete rank-one valuation base* {lean}`O` with pseudouniformiser
{lean}`ϖ`: {lean}`O` has Krull dimension one, {lean}`ϖ` is nonzero and not a unit, the topology of
{lean}`O` is the {lean}`ϖ`-adic topology, and {lean}`O` is {lean}`ϖ`-adically separated and
complete. That {lean}`O` is a valuation ring and a domain is assumed separately where it is used. -/
class IsCompleteRankOneBase (O : Type*) [CommRing O] [TopologicalSpace O] (ϖ : O) : Prop where
  /-- The base has Krull dimension one. -/
  ringKrullDim_eq_one : ringKrullDim O = 1
  /-- The pseudouniformiser is nonzero. -/
  ne_zero : ϖ ≠ 0
  /-- The pseudouniformiser is not a unit. -/
  not_isUnit : ¬ IsUnit ϖ
  /-- The topology of the base is the {lean}`ϖ`-adic topology. -/
  isAdic : IsAdic (Ideal.span {ϖ})
  /-- The base is {lean}`ϖ`-adically separated and complete. -/
  isAdicComplete : IsAdicComplete (Ideal.span {ϖ}) O

namespace IsCompleteRankOneBase

variable {O : Type*} [CommRing O] [TopologicalSpace O] (ϖ : O) [IsCompleteRankOneBase O ϖ]

-- A complete rank-one valuation base is `ϖ`-adically separated and complete; registering this
-- lets lemmas stated with `[IsHausdorff (Ideal.span {ϖ}) O]` apply to such a base directly.
attribute [instance] IsCompleteRankOneBase.isAdicComplete

include ϖ

/-- A complete rank-one valuation base is a nonarchimedean topological ring, since its topology is
the {lean}`ϖ`-adic one. -/
theorem nonarchimedeanRing : NonarchimedeanRing O :=
  (isAdic (O := O) (ϖ := ϖ)) ▸ (Ideal.span {ϖ}).nonarchimedean

/-- A complete rank-one valuation base is an adic ring of finite ideal type, with ideal of
definition $`(\varpi)`. -/
theorem isAdicRing [IsTopologicalRing O] : IsAdicRing O :=
  ⟨Ideal.span {ϖ}, ⟨{ϖ}, by simp⟩, isAdic, isAdicComplete⟩

end IsCompleteRankOneBase

end TauCeti.Huber
