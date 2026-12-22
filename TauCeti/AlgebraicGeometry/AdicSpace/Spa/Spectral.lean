/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.OfIdeal
public import TauCeti.AlgebraicGeometry.AdicSpace.SpvOfIdeal.Spectral
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum is spectral: Wedhorn's Theorem 7.35

*Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), Theorem 7.35.*

For any subring $`\mathrm{Aplus}`, the subspace {name}`TauCeti.ValuationSpectrum.spa`
$`\mathrm{Aplus}` is pro-constructible in $`\operatorname{Spv}(A, IA)` and is therefore a spectral
space: by Theorem 7.10 its trace on the subspace is the intersection of the trace of
$`\operatorname{Cont}(A)` — closed there, by Corollary 7.12 — with the trace of the sub-unit locus
of $`\mathrm{Aplus}`, pro-constructible by
{name (full := TauCeti.ValuationSpectrum.isProConstructible_val_preimage_setOfPred_forall_vle_one)}`isProConstructible_val_preimage_setOfPred_forall_vle_one`,
and pro-constructible subspaces of spectral spaces are spectral. At a ring of integral elements
$`\mathrm{Aplus} = A^{+}` this specializes to Wedhorn's Theorem 7.35 for the adic spectrum
$`\operatorname{Spa}(A, A^{+})`; the statements hold for an arbitrary subring.

Both inputs are proved on the subspace side rather than transported from $`\operatorname{Spv}(A)`:
the inclusion $`\operatorname{Spv}(A, I) \to \operatorname{Spv}(A)` is not spectral, so the general
preservation theorems are unavailable along it.

## Main results

* {forward}`TauCeti.ValuationSpectrum.spa_subset_spvOfIdeal` :
  $`\operatorname{Spa}(A, A^{+}) \subseteq \operatorname{Spv}(A, IA)`.
* {forward}`TauCeti.ValuationSpectrum.isProConstructible_val_preimage_spa` : the
  pro-constructibility of {name}`TauCeti.ValuationSpectrum.spa` $`\mathrm{Aplus}` in
  $`\operatorname{Spv}(A, IA)` — Theorem 7.35's first half at a ring of integral elements.
* {forward}`TauCeti.ValuationSpectrum.spectralSpace_spa_of_pairOfDefinition`, and the
  {name}`SpectralSpace` $`(\operatorname{spa}(\mathrm{Aplus}))` instance for Huber rings :
  {name}`TauCeti.ValuationSpectrum.spa` $`\mathrm{Aplus}` is a spectral space — Wedhorn's Theorem
  7.35 at a ring of integral elements.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- $`\operatorname{spa}(\mathrm{Aplus}) \subseteq \operatorname{Spv}(A, IA)`: the space consists of
continuous points, and continuous points lie in $`\operatorname{Spv}(A, IA)` (Theorem 7.10's
inclusion). -/
theorem spa_subset_spvOfIdeal (P : PairOfDefinition A) (Aplus : Subring A) :
    spa Aplus ⊆ spvOfIdeal P.extendedIdealOfDefinition
      ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩ :=
  (spa_subset_cont Aplus).trans
    (cont_subset_spvOfIdeal_extendedIdealOfDefinition P)

/-- The trace of {lean}`spa Aplus` on $`\operatorname{Spv}(A, IA)` is pro-constructible — the
intersection of the closed trace of $`\operatorname{Cont}(A)` (Corollary 7.12) with the
pro-constructible trace of the sub-unit locus. At a ring of integral elements this is the first half
of Wedhorn's Theorem 7.35. -/
theorem isProConstructible_val_preimage_spa (P : PairOfDefinition A) (Aplus : Subring A) :
    IsProConstructible (Subtype.val ⁻¹' spa Aplus :
      Set (spvOfIdeal P.extendedIdealOfDefinition
        ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩)) := by
  have := spectralSpace_spvOfIdeal P.extendedIdealOfDefinition
    ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩
  rw [spa_def, Set.preimage_inter]
  exact (isClosed_val_preimage_cont P).isProConstructible.inter
    (isProConstructible_val_preimage_setOfPred_forall_vle_one _ _ (Aplus : Set A))

/-- {lean}`spa Aplus` is a spectral space, from an explicit pair of definition: its trace on
$`\operatorname{Spv}(A, IA)` is pro-constructible, hence spectral, so
{name}`Topology.IsEmbedding.spectralSpace_preimage_iff` carries it back along the subtype embedding.
At a ring of integral elements this is Wedhorn's Theorem 7.35; the instance below supplies it for
any Huber ring without naming a pair. -/
theorem spectralSpace_spa_of_pairOfDefinition (P : PairOfDefinition A) (Aplus : Subring A) :
    SpectralSpace (spa Aplus) := by
  have := spectralSpace_spvOfIdeal P.extendedIdealOfDefinition
    ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩
  have hsub : spa Aplus ⊆ Set.range ((↑) : spvOfIdeal P.extendedIdealOfDefinition
      ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩ → Spv A) := by
    rw [Subtype.range_val]
    exact spa_subset_spvOfIdeal P Aplus
  exact (Topology.IsEmbedding.subtypeVal.spectralSpace_preimage_iff hsub).mp
    (isProConstructible_val_preimage_spa P Aplus).spectralSpace

/-- *Wedhorn Theorem 7.35* (at a ring of integral elements): over a Huber ring, {lean}`spa Aplus`
is a spectral space — by instance synthesis, with the pair of definition chosen from
{name}`IsHuberRing.nonempty_pairOfDefinition`. -/
instance [IsHuberRing A] (Aplus : Subring A) : SpectralSpace (spa Aplus) :=
  (IsHuberRing.nonempty_pairOfDefinition (A := A)).elim
    fun P ↦ spectralSpace_spa_of_pairOfDefinition P Aplus

end TauCeti.ValuationSpectrum
