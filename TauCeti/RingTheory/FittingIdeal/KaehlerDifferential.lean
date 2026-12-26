/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Flat.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Fitting ideals of Kähler differentials of a finitely generated algebra

If $`S` is generated as an $`R`-algebra by a finite family indexed by $`\iota`, then $`\Omega[S/R]`
is a quotient of the free module on the differentials of the generators
({name}`Algebra.Extension.toKaehler_surjective`), so $`\operatorname{Fitt}_k(\Omega[S/R])` is the
unit ideal once $`k \ge \#\iota`. In particular the singular locus
$`S / \operatorname{Fitt}_k(\Omega[S/R])` is empty in that range.

The ideal
$`\operatorname{comap}_{R \to S_q}(\operatorname{map}_{S \to S_q}(\operatorname{Fitt}_1(\Omega[S/R])))`
of $`R` cut out by the singular locus at a prime $`q` of $`S` does not change along a flat, formally
étale map $`S \to T` ({forward}`TauCeti.comap_map_fittingIdeal_localization_comap_eq`).
-/

public section

open TauCeti

namespace Algebra.Generators

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite S Ω[S⁄R]]
  [Finite ι]

/-- If {lean}`S` is generated over {lean}`R` by a finite family indexed by {lean}`ι`, then
$`\operatorname{Fitt}_k(\Omega[S/R]) = S` for every $`k \ge \#\iota`: {lean}`Ω[S⁄R]` is a quotient
of the free module of rank $`\#\iota` on the differentials of the generators. -/
theorem fittingIdeal_kaehlerDifferential_eq_top (P : Generators R S ι) {k : ℕ}
    (hk : Nat.card ι ≤ k) : fittingIdeal S Ω[S⁄R] k = ⊤ := by
  nontriviality S
  have := Fintype.ofFinite ι
  let b := P.cotangentSpaceBasis
  have : Module.Free S P.toExtension.CotangentSpace := .of_basis b
  have : Module.Finite S P.toExtension.CotangentSpace := .of_basis b
  exact fittingIdeal_eq_top_of_surjective P.toExtension.toKaehler_surjective
    (by rwa [Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card])

end Algebra.Generators

namespace TauCeti

/-- The ideal of {lean}`R` cut out by the singular locus at a prime does not change along a flat,
formally étale map $`S \to T`: it is the same at a prime {lean}`Q` of {lean}`T` and at $`Q \cap S`.
The first Fitting ideal of the differentials base-changes along $`S \to T`, and
$`S_{Q \cap S} \to T_Q` is faithfully flat. -/
theorem comap_map_fittingIdeal_localization_comap_eq {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Module.Finite S Ω[S⁄R]] [Algebra S T] [Algebra.FormallyEtale S T]
    [Module.Flat S T] [Algebra R T] [IsScalarTower R S T] [Module.Finite T Ω[T⁄R]] (Q : Ideal T)
    [Q.IsPrime] :
    ((fittingIdeal S Ω[S⁄R] 1).map
        (algebraMap S (Localization.AtPrime (Q.comap (algebraMap S T))))).comap
      (algebraMap R (Localization.AtPrime (Q.comap (algebraMap S T)))) =
      ((fittingIdeal T Ω[T⁄R] 1).map (algebraMap T (Localization.AtPrime Q))).comap
        (algebraMap R (Localization.AtPrime Q)) := by
  have hST : fittingIdeal T Ω[T⁄R] 1 = (fittingIdeal S Ω[S⁄R] 1).map (algebraMap S T) :=
    IsBaseChange.fittingIdeal_eq_map (KaehlerDifferential.isBaseChange_of_formallyEtale R S T) 1
  rw [IsScalarTower.algebraMap_eq R S, ← Ideal.comap_comap,
    ← Ideal.comap_map_localization_atPrime_of_flat, Ideal.comap_comap,
    ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq S T, ← Ideal.map_map, ← hST]

end TauCeti
