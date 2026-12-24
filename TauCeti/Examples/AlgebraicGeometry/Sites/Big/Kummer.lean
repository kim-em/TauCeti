/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Kummer
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the Kummer sequence for $`n = 1`

For $`n = 1` the Kummer sequence $`0 \to \mu_n \to \mathbb{G}_m \to \mathbb{G}_m \to 0` of a scheme
$`S` ({name}`AlgebraicGeometry.Scheme.kummerSequence`) reads
$`0 \to 0 \to \mathbb{G}_m = \mathbb{G}_m \to 0`: the sheaf $`\mu_1` of first roots of unity is zero
({forward (full := TauCeti.AlgebraicGeometry.KummerSequenceExamples.isZero_kummerSequence_one_X₁)}`isZero_kummerSequence_one_X₁`)
and the first power map is the identity
({forward (full := TauCeti.AlgebraicGeometry.KummerSequenceExamples.kummerSequence_one_g)}`kummerSequence_one_g`).
So for $`n = 1` the sequence is short exact for every topology on which it is defined (one whose
sheaves the fpqc sheaves restrict to)
({forward (full := TauCeti.AlgebraicGeometry.KummerSequenceExamples.kummerSequence_one_shortExact)}`kummerSequence_one_shortExact`),
with no invertibility or fppf hypothesis.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.KummerSequenceExamples

universe u

variable (S : Scheme.{u}) (J : GrothendieckTopology Scheme.{u})
  [(𝟭 (Over S)).IsContinuous (J.over S) (Scheme.fpqcTopology.over S)]

/-- *For $`n = 1` the Kummer sequence starts with $`0`*: its first term $`\mu_1` is zero. -/
theorem isZero_kummerSequence_one_X₁ : IsZero (Scheme.kummerSequence S J 1).X₁ := by
  rw [Scheme.kummerSequence_X₁]
  exact Functor.map_isZero _ (Scheme.isZero_mu_one S)

/-- *For $`n = 1` the Kummer sequence reads $`\mathbb{G}_m = \mathbb{G}_m`*: its second map is the
identity. -/
theorem kummerSequence_one_g : (Scheme.kummerSequence S J 1).g = 𝟙 _ := by
  rw [Scheme.kummerSequence_g, Scheme.powHom_one]
  exact CategoryTheory.Functor.map_id _ _

/-- *For $`n = 1` the Kummer sequence is short exact* for every topology {lean}`J` on which it is
defined (fpqc sheaves restrict to {lean}`J`-sheaves), with no invertibility or fppf hypothesis: it
is $`0 \to 0 \to \mathbb{G}_m = \mathbb{G}_m \to 0`. -/
theorem kummerSequence_one_shortExact : (Scheme.kummerSequence S J 1).ShortExact := by
  have hg : IsIso (Scheme.kummerSequence S J 1).g := by
    rw [kummerSequence_one_g]
    exact IsIso.id _
  have : Sheaf.IsLocallySurjective (Scheme.kummerSequence S J 1).g := inferInstance
  exact ShortComplex.shortExact_of_isLocallySurjective (Scheme.isLimitMuKernelForkMap S J 1)

end TauCeti.AlgebraicGeometry.KummerSequenceExamples
