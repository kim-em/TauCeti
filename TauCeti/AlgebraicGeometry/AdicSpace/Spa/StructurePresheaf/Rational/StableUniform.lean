/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Topology
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Stably uniform affinoids are sheafy

Let $`A` be a stably uniform Tate ring: every rational localisation $`A\langle T/s\rangle` is
uniform. Let $`P` be a pair of definition whose ring of definition lies in $`A^+`, and $`A^+` a
subring of power-bounded elements. Buzzard and Verberkmoes prove that the structure presheaf of
$`X = \operatorname{Spa}(A, A^+)` is a sheaf. This file proves this for the presentation-limit
structure presheaf, as a sheaf of complete separated topological rings, and deduces that every
stably uniform Tate ring is sheafy.

Stable uniformity passes to rational localisations, and over a stably uniform ring two-piece Laurent
covers of rational subsets glue, with the topology on sections induced by restriction to the two
pieces. So it satisfies {name}`TauCeti.ValuationSpectrum.ContinuousLaurentGluing`
({name (full := TauCeti.ValuationSpectrum.continuousLaurentGluing_isStablyUniform)}`continuousLaurentGluing_isStablyUniform`).
Wedhorn's reduction of Lemma 8.34 from Laurent covers to arbitrary rational covers, and from
rational covers to all opens, therefore applies, exactly as for strongly noetherian Tate rings. No
noetherian hypothesis is used.

## Main results

* {forward}`TauCeti.ValuationSpectrum.isSheafFor_ofArrows_spaRationalOpens_of_iSup_eq_of_isStablyUniform`:
  over a stably uniform Tate ring, the presentation-limit presheaf of sets satisfies the sheaf
  condition for every cover of a rational subset by rational subsets.
* {forward}`TauCeti.ValuationSpectrum.isSheaf_underlying_presentationLimitPresheaf_of_isStablyUniform`:
  over a stably uniform Tate ring, the presheaf of sets underlying the presentation-limit
  structure presheaf is a sheaf on all opens.
* {forward}`TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_isStablyUniform` : over a
  stably uniform Tate ring, the presentation-limit structure presheaf is a sheaf of complete
  separated topological rings.
* {forward}`TauCeti.Huber.isSheafyForEveryPresentation_of_isStablyUniform` : every ring of integral
  elements of a stably uniform Tate ring satisfies
  {name}`TauCeti.Huber.IsSheafyForEveryPresentation`.
* {forward}`TauCeti.Huber.isSheafyRing_of_isStablyUniform` : a stably uniform Tate ring is sheafy.

## References

* K. Buzzard, A. Verberkmoes, _Stably uniform affinoids are sheafy_, J. reine angew. Math. 740
  (2018), 25–39, Theorem 7.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Lemma 8.34 and
  Definition 8.26.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.Huber

universe v

namespace TauCeti.ValuationSpectrum

variable {A : Type v} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
  [IsStablyUniform A] (P : PairOfDefinition A) {Aplus : Subring A}

/-- *Gluing along rational covers of a stably uniform affinoid.* Let {lean}`A` be a stably uniform
Tate ring, {lean}`P` a pair of definition whose ring of definition lies in $`A^+`, $`A^+` a subring
of power-bounded elements and {lean}`W` a rational subset of $`\operatorname{Spa}(A, A^+)`. The
presentation-limit presheaf, as a presheaf of sets, satisfies the sheaf condition for every family
of rational subsets of {lean}`W` whose union is {lean}`W`. The ring need not be complete or
Hausdorff, and the family may be infinite or empty. -/
theorem isSheafFor_ofArrows_spaRationalOpens_of_iSup_eq_of_isStablyUniform
    (hP : P.ringOfDefinition ≤ Aplus) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    {W : Opens ↥(spa Aplus)} (hW : W ∈ spaRationalOpens Aplus) {ι : Type*}
    {U : ι → Opens ↥(spa Aplus)} (hU : ∀ i, U i ∈ spaRationalOpens Aplus) (hcov : ⨆ i, U i = W) :
    (Presieve.ofArrows U fun i ↦ homOfLE ((le_iSup U i).trans_eq hcov)).IsSheafFor
      (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) :=
  isSheafFor_ofArrows_spaRationalOpens_of_iSup_eq_of_laurentGluing P laurentGluing_isStablyUniform
    (inferInstanceAs (IsStablyUniform A)) hP hAplus hW hU hcov

/-- *Buzzard–Verberkmoes for the presheaf of sets.* Let {lean}`A` be a stably uniform Tate ring,
{lean}`P` a pair of definition whose ring of definition lies in $`A^+`, and $`A^+` a subring of
power-bounded elements. The presheaf of sets underlying the presentation-limit structure presheaf of
$`\operatorname{Spa}(A, A^+)` is a sheaf on all opens. The ring need not be complete or Hausdorff.
-/
theorem isSheaf_underlying_presentationLimitPresheaf_of_isStablyUniform
    (hP : P.ringOfDefinition ≤ Aplus) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) :=
  isSheaf_underlying_presentationLimitPresheaf_of_laurentGluing P laurentGluing_isStablyUniform
    (inferInstanceAs (IsStablyUniform A)) hP hAplus

/-- *Buzzard–Verberkmoes: stably uniform Tate pairs are sheafy.* Let {lean}`A` be a stably uniform
Tate ring, {lean}`P` a pair of definition whose ring of definition lies in $`A^+`, and $`A^+` a
subring of power-bounded elements. The presentation-limit structure presheaf of
$`\operatorname{Spa}(A, A^+)` is a sheaf of complete separated topological rings on all opens. The
ring need not be complete or Hausdorff. -/
theorem isSheaf_presentationLimitPresheaf_of_isStablyUniform
    (hP : P.ringOfDefinition ≤ Aplus) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus) :=
  isSheaf_presentationLimitPresheaf_of_continuousLaurentGluing P
    continuousLaurentGluing_isStablyUniform (inferInstanceAs (IsStablyUniform A)) hP hAplus

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber

open TauCeti.ValuationSpectrum

/-- *Stably uniform Tate pairs are sheafy* (Buzzard–Verberkmoes): every ring of integral elements
$`A^+` of a stably uniform Tate ring {lean}`A` satisfies
{name}`TauCeti.Huber.IsSheafyForEveryPresentation`, so the structure presheaf of
$`\operatorname{Spa}(A, A^+)` is a sheaf of complete separated topological rings. {lean}`A` need not
be complete or Hausdorff. -/
theorem isSheafyForEveryPresentation_of_isStablyUniform {A : Type v} [CommRing A]
    [UniformSpace A] [IsTopologicalRing A] [IsTateRing A] [IsStablyUniform A]
    {Aplus : Subring A} (hAplus : IsRingOfIntegralElements Aplus) :
    IsSheafyForEveryPresentation Aplus :=
  ⟨hAplus, fun P hP ↦
    isSheaf_presentationLimitPresheaf_of_isStablyUniform P hP hAplus.isPowerBounded_of_mem⟩

/-- *A stably uniform Tate ring is sheafy* in the sense of Wedhorn's Definition 8.26
({name}`TauCeti.Huber.IsSheafyRing`). This is the ring-level form of the theorem of Buzzard and
Verberkmoes. {lean}`A` need not be complete or Hausdorff: its completion {forward_lean}`Â` is stably
uniform ({name}`TauCeti.Huber.IsStablyUniform.completion`), so every ring of integral elements of
{forward_lean}`Â` is sheafy by
{name}`TauCeti.Huber.isSheafyForEveryPresentation_of_isStablyUniform`. -/
theorem isSheafyRing_of_isStablyUniform {A : Type v} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [IsStablyUniform A] :
    IsSheafyRing A :=
  isSheafyRing_iff.mpr fun _ ↦ isSheafyForEveryPresentation_of_isStablyUniform

end TauCeti.Huber
