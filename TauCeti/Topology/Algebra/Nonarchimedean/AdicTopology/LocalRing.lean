/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic topologies on finite local algebras

For a module-finite algebra $`R \to S` of commutative local rings, some positive power of the
maximal ideal $`\mathfrak{m}_S` lies in $`\mathfrak{m}_R S`
({name}`TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map`) while
$`\mathfrak{m}_R S \le \mathfrak{m}_S`, so the two filtrations by ideal powers are cofinal and
induce the same adic topology on $`S` ({forward}`IsLocalRing.maximalIdeal_adicTopology_eq_map`),
without any Noetherian hypothesis.

## Main results

* {forward}`IsLocalRing.maximalIdeal_adicTopology_eq_map`: for a finite local algebra $`R \to S`,
  the intrinsic maximal-ideal-adic topology coincides with the coefficient-induced adic topology.
-/

public section

/-- For a finite local algebra $`R \to S`, the intrinsic $`\mathfrak{m}_S`-adic topology coincides
with the $`(\mathfrak{m}_R S)`-adic topology induced from the coefficients. -/
theorem IsLocalRing.maximalIdeal_adicTopology_eq_map (R S : Type*)
    [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    (IsLocalRing.maximalIdeal S).adicTopology =
      ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).adicTopology := by
  let := (IsLocalRing.maximalIdeal S).adicTopology
  obtain ⟨N, -, hN⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := S)
  refine (IsAdic.isAdic_iff_isOpen_and_exists_pow_le (I := IsLocalRing.maximalIdeal S)
    (J := (IsLocalRing.maximalIdeal R).map (algebraMap R S)) rfl).mpr ⟨?_, 1, ?_⟩
  · have : IsTopologicalRing S := (IsLocalRing.maximalIdeal S).nonarchimedean.toIsTopologicalRing
    exact Submodule.isOpen_mono hN (IsAdic.isOpen_pow (I := IsLocalRing.maximalIdeal S) rfl N)
  · rw [pow_one, Ideal.map_le_iff_le_comap]
    exact (Ideal.comap_eq_maximalIdeal_of_isIntegral (IsLocalRing.maximalIdeal S)).ge
