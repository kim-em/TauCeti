/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.OfIdeal
public import TauCeti.AlgebraicGeometry.AdicSpace.SpvOfIdeal.Spectral
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Cont}(A)` is a spectral space: the second half of Wedhorn's Corollary 7.12

*Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), Corollary 7.12.*

The continuous points of the valuation spectrum of a Huber ring form a spectral space. Wedhorn draws
this as a corollary of Theorem 7.10: $`\operatorname{Cont}(A)` is closed in
$`\operatorname{Spv}(A, IA)`, and a closed subspace of a spectral space is spectral.

The closedness half is {name}`TauCeti.ValuationSpectrum.isClosed_val_preimage_cont`; this file draws
the conclusion. A closed subset is in particular pro-constructible, hence spectral in the spectral
space $`\operatorname{Spv}(A, IA)`, so {name}`Topology.IsEmbedding.spectralSpace_preimage_iff`
carries it back along the subtype embedding, using the Theorem 7.10 inclusion
$`\operatorname{Cont}(A) \subseteq \operatorname{Spv}(A, IA)`.

The argument is run on the subspace and transported back along a homeomorphism rather than carried
out in $`\operatorname{Spv}(A)`, because the inclusion
$`\operatorname{Spv}(A, IA) \to \operatorname{Spv}(A)` is not a spectral map (Remark 7.6) and the
general preservation theorems are therefore unavailable along it.

## Main results

* {forward}`TauCeti.ValuationSpectrum.spectralSpace_cont_of_pairOfDefinition` :
  $`\operatorname{Cont}(A)` is a spectral space, from an explicit pair of definition.
* The $`\operatorname{SpectralSpace}(\operatorname{cont}(A))` instance for a Huber ring, which names
  no pair.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- *Wedhorn Corollary 7.12*, the spectrality half, from an explicit pair of definition: the trace
of $`\operatorname{Cont}(A)` on $`\operatorname{Spv}(A, IA)` is closed, hence pro-constructible, and
$`\operatorname{Cont}(A)` is homeomorphic to that trace. -/
theorem spectralSpace_cont_of_pairOfDefinition (P : PairOfDefinition A) :
    SpectralSpace (cont A) := by
  -- `IsClosed.isProConstructible` reads the spectrality of `Spv (A, IA)` off the context.
  have := spectralSpace_spvOfIdeal P.extendedIdealOfDefinition
    ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩
  have hsub : cont A ⊆ Set.range ((↑) : spvOfIdeal P.extendedIdealOfDefinition
      ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩ → Spv A) := by
    rw [Subtype.range_val]
    exact cont_subset_spvOfIdeal_extendedIdealOfDefinition P
  exact (Topology.IsEmbedding.subtypeVal.spectralSpace_preimage_iff hsub).mp
    (isClosed_val_preimage_cont P).isProConstructible.spectralSpace

/-- *Wedhorn Corollary 7.12*: over a Huber ring the continuous points form a spectral space — by
instance synthesis, with the pair of definition chosen from
{name}`IsHuberRing.nonempty_pairOfDefinition`, so that the statement mentions no pair. That the
space does not depend on the pair is already true by construction:
{name}`TauCeti.ValuationSpectrum.cont` is defined from the topology of {lean}`A` alone. -/
instance [IsHuberRing A] : SpectralSpace (cont A) :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim spectralSpace_cont_of_pairOfDefinition

end TauCeti.ValuationSpectrum
