/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational covers when every prime ideal is open

When every prime ideal of $`A` is open, for instance when $`A` is discrete, the trivial valuation of
every prime is a point of $`\operatorname{Spa}(A, A^+)`, whatever the plus ring $`A^+`
({name (full := TauCeti.ValuationSpectrum.trivialSection_mem_spa_iff)}`trivialSection_mem_spa_iff`).
The trivial valuation of a prime $`\mathfrak{p}` takes only the values $`0` and $`1`, so it lies in
the rational subset $`R(T/s)` exactly when $`s \notin \mathfrak{p}`
({name (full := TauCeti.ValuationSpectrum.trivialSection_mem_rationalSubset_iff)}`trivialSection_mem_rationalSubset_iff`,
in the rational-subset API). Testing a covering of rational subsets on these points turns it into a
statement about prime ideals.

If $`R(T/s) \subseteq \bigcup_j R(T_j/s_j)`, then the images of the $`s_j` generate the unit ideal
of the localization $`A_s`: a maximal ideal of $`A_s` containing all of them would contract to a
prime $`\mathfrak{p} \not\ni s` of $`A` containing every $`s_j`, and the trivial valuation of
$`\mathfrak{p}` would lie in $`R(T/s)` but in no $`R(T_j/s_j)`. This is the step of Wedhorn's
Theorem 8.28 in the discrete case that reduces a rational covering of $`R(T/s)` to the principal
open covering of $`\operatorname{Spec} A_s` by the $`D(s_j)`. With it, for a finite cover, the
exactness of the Čech complex of localizations
({name (scope := "TauCeti.Algebra.Module.LocalizedModule.Cech")}`TauCeti.cechComplexLocalization_exact`)
applies to the $`A_s`-module $`M_s` and the family $`(s_j / 1)`, for every $`A`-module $`M`. The
case of a single rational subset says that $`R(T'/s') \subseteq R(T/s)` makes $`s` invertible in
$`A_{s'}`
({forward (full := TauCeti.ValuationSpectrum.isUnit_algebraMap_of_rationalSubset_subset)}`isUnit_algebraMap_of_rationalSubset_subset`),
so the localization maps $`A_s \to A_{s'}` exist.

The covering hypothesis cannot be dropped: for discrete $`k[T]` with plus ring $`k`, the trivial
valuation with support $`(T)` lies in $`R(1/1)` but not in $`R(1, T/T)`, and $`T` does not generate
the unit ideal.

## Main results

* {forward}`TauCeti.ValuationSpectrum.span_eq_top_of_rationalSubset_subset_iUnion`: if every prime
  is open and $`R(T/s) \subseteq \bigcup_j R(T_j/s_j)`, the $`s_j` generate the unit ideal of
  $`A_s`.
* {forward}`TauCeti.ValuationSpectrum.isUnit_algebraMap_of_rationalSubset_subset`: if every prime is
  open and $`R(T'/s') \subseteq R(T/s)`, then $`s` is a unit of $`A_{s'}`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark 4.6 and Theorem
  8.28, case (c).
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}

/-- *Rational covers when every prime is open.* If every prime ideal of {lean}`A` is open (for
instance, {lean}`A` is discrete) and the rational subsets $`R(T_j/s_j)` cover $`R(T/s)`, then the
images of the $`s_j` generate the unit ideal of the localization $`A_s`. So, for a finite cover, the
Čech complex of localizations of $`M_s` at the $`s_j` is exact for every {lean}`A`-module $`M`
({name (scope := "TauCeti.Algebra.Module.LocalizedModule.Cech")}`TauCeti.cechComplexLocalization_exact`).
The index type is arbitrary here and the plus ring plays no role. -/
theorem span_eq_top_of_rationalSubset_subset_iUnion {T : Finset A} {s : A} (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hopen : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → IsOpen (𝔭 : Set A)) {ι : Type*} {T' : ι → Finset A}
    {σ : ι → A} (hcov : rationalSubset Aplus T s ⊆ ⋃ j, rationalSubset Aplus (T' j) (σ j)) :
    Ideal.span (Set.range fun j ↦ algebraMap A S (σ j)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  let p : PrimeSpectrum A := ⟨𝔪.comap (algebraMap A S), h𝔪.isPrime.comap _⟩
  have hs : s ∉ p.asIdeal := fun h ↦
    h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit s))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
    (hcov ((trivialSection_mem_rationalSubset_iff Aplus T s p).mpr ⟨hopen _ p.isPrime, hs⟩))
  exact ((trivialSection_mem_rationalSubset_iff Aplus _ _ p).mp hj).2
    (hle (Ideal.subset_span ⟨j, rfl⟩))

/-- If every prime ideal of {lean}`A` is open and $`R(T'/s') \subseteq R(T/s)`, then {lean}`s`
becomes a unit in the localization $`A_{s'}`. This is the one-member case of
{name}`span_eq_top_of_rationalSubset_subset_iUnion`. -/
theorem isUnit_algebraMap_of_rationalSubset_subset {T T' : Finset A} {s s' : A} (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s' S]
    (hopen : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → IsOpen (𝔭 : Set A))
    (h : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    IsUnit (algebraMap A S s) := by
  have hspan := span_eq_top_of_rationalSubset_subset_iUnion (T := T') (s := s') S hopen
    (ι := Unit) (T' := fun _ ↦ T) (σ := fun _ ↦ s) (by rwa [Set.iUnion_const])
  rwa [Set.range_const, Ideal.span_singleton_eq_top] at hspan

end TauCeti.ValuationSpectrum

end
