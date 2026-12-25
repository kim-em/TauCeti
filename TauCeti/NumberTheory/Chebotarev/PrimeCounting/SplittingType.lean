/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.SplittingType
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import scripts.DocRoles

set_option doc.verso true

/-!
# Natural density of splitting types in nonnormal extensions

For an intermediate extension $`E/K` of a finite Galois extension $`L/K`, the splitting type of a
prime of $`K` is the multiset of residue degrees of the primes of $`E` above it. Away from the
primes ramified in $`L`, the primes with a prescribed splitting type $`\mu` form the disjoint union
of the Frobenius fibres whose coset permutations on
$`\operatorname{Gal}(L/K) / \operatorname{Gal}(L/E)` have full cycle type $`\mu`
({name}`NumberField.Chebotarev.setOf_map_inertiaDeg_eq_sdiff_ramifiedPrimes`).

Natural-density Chebotarev applies to each of these fibres, natural density is additive on finite
disjoint unions, and the finitely many ramified primes do not change a natural density. Hence the
primes with splitting type $`\mu` have natural density equal to the proportion of
$`\operatorname{Gal}(L/K)` whose action on the cosets of $`\operatorname{Gal}(L/E)` has full cycle
type $`\mu`. Since natural density implies Dirichlet density, this strengthens
{name}`NumberField.Chebotarev.hasDirichletDensity_setOf_map_inertiaDeg_eq`.

## Main results

* {forward}`NumberField.Chebotarev.hasNaturalDensity_setOf_map_inertiaDeg_eq`: the primes of $`K`
  with residue-degree multiset $`\mu` in $`E` have natural density the sum of
  $`\#C / \#\operatorname{Gal}(L/K)` over the conjugacy classes acting on Galois cosets with full
  cycle type $`\mu`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §9 and Chapter VII, §13.
-/

public section

open IsDedekindDomain (HeightOneSpectrum)
open MulAction
open scoped NumberField

namespace NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

open scoped Classical in
/-- *Natural-density Chebotarev for splitting types.* The primes with residue-degree multiset
{lean}`μ` in {lean}`E` have natural density the total proportion of elements whose action on
$`\operatorname{Gal}(L/K) / \operatorname{Gal}(L/E)` has full cycle type {lean}`μ`, expressed as a
sum of conjugacy-class proportions. No normality of $`E/K` or realizability hypothesis on {lean}`μ`
is needed. -/
theorem hasNaturalDensity_setOf_map_inertiaDeg_eq
    (E : IntermediateField K L) (μ : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 E))).val.map
          (fun P => P.val.inertiaDeg (𝓞 K)) = μ}
      (∑ C ∈ Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) =>
        (toPerm C.out : Equiv.Perm ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup)).fullCycleType = μ),
          (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) := by
  have hdensity := NumberField.Set.hasNaturalDensity_biUnion_finset
    (s := Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) =>
      (toPerm C.out : Equiv.Perm ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup)).fullCycleType = μ))
    (fun C _ => hasNaturalDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)
  rw [← setOf_map_inertiaDeg_eq_sdiff_ramifiedPrimes K L E μ] at hdensity
  apply hdensity.of_finite_symmDiff
  exact (ramifiedPrimes K L).finite_toSet.subset (by
    intro 𝔭 h𝔭
    simp only [Set.mem_symmDiff, Set.mem_sdiff] at h𝔭
    tauto)

end NumberField.Chebotarev
