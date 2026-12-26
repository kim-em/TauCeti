/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring of integers of a completion as an algebra over the $`S`-integers

Let $`R` be a Dedekind domain with fraction field $`K` and $`S` a set of height-one primes of $`R`.
Every $`S`-integer is integral at each place $`v \notin S`, so the ring of integers $`\mathcal{O}_v`
of the completion $`K_v` is an algebra over the $`S`-integers {name}`Set.integer` of $`S` and $`K`.
This file records this as the subalgebra
{forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra` of $`K_v` over
{name}`Set.integer` of $`S` and $`K`. It is the coefficient ring of the integral points
$`\operatorname{Hom}_{\mathcal{O}_{K,S}}(\mathcal{H}, \mathcal{O}_v)` of an integral model
$`\mathcal{H}` over the $`S`-integers.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For a place $`v \notin S`, the ring of integers $`\mathcal{O}_v` of the completion $`K_v`, as a
subalgebra of $`K_v` over the {lean}`S`-integers {lean}`S.integer K`: an {lean}`S`-integer is
integral at every place outside {lean}`S`. -/
noncomputable def adicCompletionIntegersSubalgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) :
    Subalgebra (S.integer K) (v.adicCompletion K) where
  toSubsemiring := (v.adicCompletionIntegers K).toSubring.toSubsemiring
  algebraMap_mem' x := (algebraMap_mem_adicCompletionIntegers_iff v (x : K)).2 (x.property v hv)

/-- Membership in {name}`adicCompletionIntegersSubalgebra` is membership in the ring of integers. -/
@[simp]
theorem mem_adicCompletionIntegersSubalgebra (v : HeightOneSpectrum R)
    {S : Set (HeightOneSpectrum R)} (hv : v ∉ S) {x : v.adicCompletion K} :
    x ∈ v.adicCompletionIntegersSubalgebra K hv ↔ x ∈ v.adicCompletionIntegers K :=
  Iff.rfl

end IsDedekindDomain.HeightOneSpectrum
