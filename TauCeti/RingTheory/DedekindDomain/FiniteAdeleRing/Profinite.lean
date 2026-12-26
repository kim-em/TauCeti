/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.ProfiniteRing
import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Profiniteness of the integral finite adeles

For a Dedekind domain $`R` with fraction field $`K`, the integral finite adeles $`\hat{O}`, the ring
{name}`IsDedekindDomain.FiniteAdeleRing.integralAdeles` of $`R` and $`K` form a topological ring
whose neighbourhoods of $`0` have the completed ideals $`N\hat{O}` ($`N \ne \bot`) as a basis
({name (full := IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_zero_completedIdeal)}`hasBasis_nhds_zero_completedIdeal`).
When $`R` has characteristic zero and finite quotients by nonzero ideals (for instance, the ring of
integers $`\mathcal{O} E` of a number field $`E`), the principal ideals $`M\hat{O}`
($`M : \mathbb{N}`, $`M \ne 0`) already form a basis of open neighbourhoods of $`0` in
{forward_lean}`Ô`
({name (full := IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_zero_span_natCast)}`hasBasis_nhds_zero_span_natCast`).

Because {forward_lean}`Ô` is Hausdorff (as a subring of the restricted product of the Hausdorff adic
completions), the intersection of the ideals $`M\hat{O}` for $`M \ne 0` is trivial. Together with
compactness of {forward_lean}`Ô` when every local integer ring $`\mathcal{O}_v` is compact
({name (full := IsDedekindDomain.FiniteAdeleRing.compactSpace_integralAdeles)}`compactSpace_integralAdeles`),
this yields the {name}`TauCeti.IsProfiniteRing` instance on {forward_lean}`Ô`. Combined with
{name (full := IsDedekindDomain.FiniteAdeleRing.hasBasis_nhds_zero_span_natCast)}`hasBasis_nhds_zero_span_natCast`,
this lets callers apply {name}`TauCeti.IsProfiniteRing.tendsto_ultralim` and
{name}`TauCeti.IsProfiniteRing.ultralim_eq_lim` directly on {forward_lean}`Ô`.

This connects the integral finite adeles directly to the profinite Hilbert 90 theorems for
$`\operatorname{GL}_n`, units, and unitary groups
({module -checked}`TauCeti.RingTheory.Hilbert90.Profinite`,
{module -checked}`TauCeti.RingTheory.Hilbert90.Unitary`).

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.isProfiniteRing_integralAdeles`: {forward_lean}`Ô`
  satisfies {name}`TauCeti.IsProfiniteRing` whenever $`R` has characteristic zero, finite quotients,
  and compact local integer rings.

## Attribution

{forward}`IsDedekindDomain.FiniteAdeleRing.isProfiniteRing_integralAdeles` generalizes the source's
theorem on profiniteness of the integral adeles (New.isProfiniteRing\_intAdeles) from the file
src/Lib/GaloisRep/Hilbert90/TameActions.lean in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), from rings of integers of number fields to arbitrary
characteristic-zero Dedekind domains with finite quotients and compact local integer rings.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- *The integral finite adeles form a profinite ring.* Whenever {lean}`R` is a characteristic-zero
Dedekind domain with finite quotients and compact local integer rings (in particular, the ring of
integers of any number field), {forward_lean}`Ô` satisfies {name}`TauCeti.IsProfiniteRing`. -/
instance isProfiniteRing_integralAdeles [CharZero R] [Ring.HasFiniteQuotients R]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    TauCeti.IsProfiniteRing (integralAdeles R K) :=
  TauCeti.IsProfiniteRing.of_compactSpace
    (fun _ hM ↦ (isOpen_span_natCast (R := R) (K := K) hM).mem_nhds (Ideal.zero_mem _))
    fun z hz ↦ by
      by_contra hne
      obtain ⟨M, hM, hsub⟩ := (hasBasis_nhds_zero_span_natCast (R := R) (K := K)).mem_iff.mp
        (isOpen_ne.mem_nhds (Ne.symm hne))
      exact hsub (Ideal.mem_span_singleton.mpr (hz M hM)) rfl

end IsDedekindDomain.FiniteAdeleRing
