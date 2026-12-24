/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Henselian local field data

A _henselian local field datum_ is a profinite group $`\Gamma` acting on an algebraically closed
field $`\Omega` of characteristic $`0` as the Galois group of $`\Omega / K`, with open stabilizers
({name}`TauCeti.IsProfiniteGaloisGroup`), such that every element of $`\Gamma` maps a valuation
subring $`A` of $`\Omega` to itself and $`A \cap K` is a discrete valuation ring with finite residue
field. The field $`K` need not be complete: the main examples are $`\Omega` an algebraic closure of
a number field $`F`, $`\Gamma` the decomposition group of a place $`A` of $`\Omega`, and $`K` the
fixed field of $`\Gamma` (the henselization of $`F` at $`A`), or $`K` a finite extension of
$`\mathbb{Q}_p` with $`\Omega` an algebraic closure.

Decomposition and inertia groups and Frobenius elements at $`A` (in
{module}`TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic`) are read at this
place: the decomposition group is all of $`\Gamma`, so the inertia group is normal in $`\Gamma` and
a Frobenius element for $`q` is an element congruent to the $`q`-th power map on $`A`; the
arithmetic Frobenius elements are those for $`q = \operatorname{residueCard}(K, A)`, the order of
the residue field of $`A \cap K`.

## Main definitions

* {forward}`TauCeti.IsLocalGaloisGroup` $`\Gamma` $`K` $`A`: the class of henselian local field
  data.
* {forward}`TauCeti.IsLocalGaloisGroup.residueCard` $`K` $`A`: the order $`q` of the residue field
  of $`A \cap K`.

## Main results

* {forward}`TauCeti.IsLocalGaloisGroup.decompositionGroup_eq_top`: the decomposition group of $`A`
  is $`\Gamma`.
* {forward}`TauCeti.IsLocalGaloisGroup.normal_inertiaGroup`: the inertia group of $`A` is normal in
  $`\Gamma`.
* {forward}`TauCeti.IsLocalGaloisGroup.isFrob_iff`: $`\sigma` is a Frobenius element for $`q` at
  $`A` exactly when $`\sigma \cdot x - x^q` lies in the maximal ideal of $`A` for every $`x \in A`.
* {forward}`TauCeti.IsLocalGaloisGroup.residueCard`,
  {forward}`TauCeti.IsLocalGaloisGroup.one_lt_residueCard`: the order $`q > 1` of the residue field
  of $`A \cap K`.

$`A` is a proper valuation subring of $`\Omega`, as $`A \cap K` is a discrete valuation ring
({name (scope := "TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing")}`ValuationSubring.ne_top_of_isDiscreteValuationRing_comap`
in {module -checked}`TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing`). That $`A` is
then the valuation subring of exactly one finite place of $`\Omega`, in the sense of absolute
values, is the bijection between finite places and proper valuation subrings, not proved here.

## Provenance

Adapted from the source's class New.IsLocalGalois and its definition New.valRingBelow in
[src/Lib/ClassField/Places/GaloisDefs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/ClassField/Places/GaloisDefs.lean)
of grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), here built on {name}`TauCeti.IsProfiniteGaloisGroup` and the decomposition groups of
{name}`ValuationSubring`. The lemmas are new.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti

/-- *Henselian local field data.* A profinite group {lean}`Γ` acting on an algebraically closed
field {lean}`Ω` of characteristic $`0` as the Galois group of $`\Omega / K` with open stabilizers,
such that every element of {lean}`Γ` maps the valuation subring {lean}`A` of {lean}`Ω` to itself,
and the valuation subring $`A \cap K =` {lean}`A.comap (algebraMap K Ω)` of {lean}`K` is a discrete
valuation ring with finite residue field. The field {lean}`K` need not be complete.

{lean}`A` is an {name}`outParam`: it is determined by {lean}`Γ` and {lean}`K` (the place fixed by
the Galois group of a henselian field is unique), and instance search finds the datum from {lean}`Γ`
and {lean}`K` alone. -/
class IsLocalGaloisGroup (Γ K : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K]
    [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A : outParam (ValuationSubring Ω)) : Prop
    extends IsProfiniteGaloisGroup Γ K Ω, IsAlgClosed Ω, CharZero Ω where
  /-- Every element of {lean}`Γ` maps {lean}`A` to itself: it lies in the decomposition group of
  {lean}`A`. -/
  mem_decompositionGroup (g : Γ) : g ∈ A.decompositionGroup Γ
  /-- The valuation subring $`A \cap K` of {lean}`K` is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing (A.comap (algebraMap K Ω))
  /-- The residue field of $`A \cap K` is finite. -/
  finite_residueField : Finite (IsLocalRing.ResidueField (A.comap (algebraMap K Ω)))

namespace IsLocalGaloisGroup

attribute [instance] IsLocalGaloisGroup.isDiscreteValuationRing
  IsLocalGaloisGroup.finite_residueField

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGaloisGroup Γ K A]

variable (K) in
include L in
/-- *The decomposition group is everything.* For a henselian local field datum, the
decomposition group of {lean}`A` is all of {lean}`Γ`. -/
theorem decompositionGroup_eq_top : A.decompositionGroup Γ = ⊤ :=
  eq_top_iff.2 fun g _ ↦ L.mem_decompositionGroup g

variable (K) in
include L in
/-- *The inertia group is normal.* For a henselian local field datum, the inertia group of {lean}`A`
is a normal subgroup of {lean}`Γ`. -/
theorem normal_inertiaGroup : (A.inertiaGroup Γ).Normal :=
  ⟨fun _ hσ g ↦ ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup Γ A hσ
    (L.mem_decompositionGroup g)⟩

variable (K) in
include L in
/-- *Frobenius elements of a henselian local field datum.* As the decomposition group of {lean}`A`
is all of {lean}`Γ`, an element {lean}`σ` is a Frobenius element for {lean}`q` at {lean}`A` exactly
when $`\sigma \cdot x - x^q` lies in the maximal ideal of {lean}`A` for every $`x \in A`. -/
theorem isFrob_iff {q : ℕ} {σ : Γ} :
    A.IsFrob Γ q σ ↔ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits := by
  rw [ValuationSubring.isFrob_iff]
  exact and_iff_right (L.mem_decompositionGroup σ)

variable (K A) in
/-- The order $`q` of the residue field of the valuation subring $`A \cap K` of {lean}`K`. The
arithmetic Frobenius elements of a henselian local field datum are the Frobenius elements for this
$`q`. -/
noncomputable def residueCard : ℕ :=
  Nat.card (IsLocalRing.ResidueField (A.comap (algebraMap K Ω)))

variable (K A) in
/-- Unfolding lemma for {name}`residueCard`: the cardinality of the residue field of $`A \cap K`. -/
theorem residueCard_def :
    residueCard K A = Nat.card (IsLocalRing.ResidueField (A.comap (algebraMap K Ω))) :=
  (rfl)

variable (K A) in
/-- A finite residue field of $`A \cap K` has more than one element. -/
theorem one_lt_residueCard [Finite (IsLocalRing.ResidueField (A.comap (algebraMap K Ω)))] :
    1 < residueCard K A :=
  Finite.one_lt_card_iff_nontrivial.2 inferInstance

end IsLocalGaloisGroup

end TauCeti
