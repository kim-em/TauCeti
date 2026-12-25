/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Basic
public import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.ResidueDegree
public import TauCeti.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime of the decomposition ring in the inertia ring

Let $`L/K` be a finite Galois extension, $`B` a domain with fraction field $`L` over a Dedekind
domain $`A` with fraction field $`K`, and $`P` a maximal ideal of $`B`. Hilbert theory cuts out the
tower $`K \subseteq D \subseteq E \subseteq L` of the decomposition and inertia fields of $`P`, with
Dedekind subrings $`A \subseteq \mathcal{O}_D \subseteq \mathcal{O}_E \subseteq B`. Writing
$`\mathcal{P}_D` and $`\mathcal{P}_E` for the primes of $`\mathcal{O}_D` and $`\mathcal{O}_E` below
$`P`, {module}`TauCeti.NumberTheory.RamificationInertia.HilbertTheory.ResidueDegree` describes
$`\mathcal{P}_D` over the base, and
{module}`TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Basic` describes $`P` over
$`\mathcal{P}_E` and $`\mathcal{P}_E` over the base.

This file supplies the middle step of the tower, $`\mathcal{P}_E` over $`\mathcal{P}_D`: the prime
$`\mathcal{P}_D` is inert in $`\mathcal{O}_E`. That is, $`\mathcal{P}_E` is the only prime of
$`\mathcal{O}_E` above $`\mathcal{P}_D`, it has ramification index $`1` over $`\mathcal{P}_D`, and
its residue degree over $`\mathcal{P}_D` is the separable residue degree $`f_s` of $`P` over the
base. These hold without separability of the residue extension at $`P`. When that extension is
separable, $`f_s` is the full residue degree $`f`: all of the residue degree of $`P` is gained
between the decomposition and inertia rings, matching the field degree $`[E : D] = f`.

## Main results

* {forward}`TauCeti.IsDecompositionField.primesOver_under_eq_singleton_under`: for every ring $`S`
  between $`\mathcal{O}_D` and $`B`, the prime of $`S` below $`P` is the only prime of $`S` above
  $`\mathcal{P}_D`; for $`S = \mathcal{O}_E` this is $`\mathcal{P}_E`.
* {forward}`TauCeti.IsInertiaField.ramificationIdx_under_eq_one_of_isDecompositionField`:
  $`\mathcal{P}_E` is unramified over $`\mathcal{P}_D`.
* {forward}`TauCeti.IsInertiaField.inertiaDeg_under_eq_finSepDegree_of_isDecompositionField`: the
  residue degree of $`\mathcal{P}_E` over $`\mathcal{P}_D` is $`f_s`.
* {forward}`TauCeti.IsInertiaField.inertiaDeg_under_eq_of_isDecompositionField`: when the residue
  extension at $`P` is separable, the residue degree of $`\mathcal{P}_E` over $`\mathcal{P}_D` is
  $`f`.

## References

* J. Neukirch, _Algebraic Number Theory_, Springer 1999, Ch. I (9.6).
-/

public section

open Ideal MulAction
open scoped Pointwise

namespace TauCeti

namespace IsDecompositionField

variable (K L : Type*) {B : Type*} [Field K] [Field L] [Algebra K L] [CommRing B] (P : Ideal B)
  [Algebra B L] [IsFractionRing B L] [MulSemiringAction Gal(L/K) B]
  [SMulDistribClass Gal(L/K) B L]
  (D 𝓞D : Type*) [Field D] [Algebra D L]
  [IsGaloisGroup (MulAction.stabilizer Gal(L/K) P) D L] [CommRing 𝓞D]
  [Algebra 𝓞D D] [IsFractionRing 𝓞D D] [Algebra 𝓞D B] [Algebra 𝓞D L] [IsScalarTower 𝓞D D L]
  [IsScalarTower 𝓞D B L]

include K L D in
/-- Let {lean}`D` be the decomposition field of {lean}`P` in $`L/K`. Then for every ring {lean}`S`
between {lean}`𝓞D` and {lean}`B`, the prime {lean}`P.under S` is the only prime of {lean}`S` above
{lean}`P.under 𝓞D`. For {lean}`S` the inertia ring, this says that the prime of the decomposition
ring below {lean}`P` stays prime there. -/
theorem primesOver_under_eq_singleton_under [P.IsPrime] [Finite (stabilizer Gal(L/K) P)]
    [IsIntegrallyClosed 𝓞D] [Algebra.IsIntegral 𝓞D B] (S : Type*) [CommRing S] [Algebra 𝓞D S]
    [Algebra S B] [IsScalarTower 𝓞D S B] [FaithfulSMul S B] :
    primesOver (P.under 𝓞D) S = {P.under S} :=
  have : Algebra.IsIntegral S B := .tower_top 𝓞D
  have := Ideal.IsDecompositionRing.of_isFractionRing Gal(L/K) P 𝓞D L D
  primesOver_eq_singleton_under_of_primesOver_eq_singleton
    (Ideal.IsDecompositionRing.primesOver_eq_singleton Gal(L/K) P 𝓞D (P.under 𝓞D))

end IsDecompositionField

namespace IsInertiaField

attribute [local instance] Ideal.Quotient.field

variable (A K L : Type*) {B : Type*} [Field K] [Field L] [Algebra K L] [CommRing A] [CommRing B]
  [Algebra A B] (P : Ideal B)
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsScalarTower A B L] [IsFractionRing B L] [MulSemiringAction Gal(L/K) B]
  [SMulDistribClass Gal(L/K) B L]

variable (D 𝓞D : Type*) [Field D] [Algebra D L]
  [IsGaloisGroup (MulAction.stabilizer Gal(L/K) P) D L] [CommRing 𝓞D]
  [Algebra 𝓞D D] [IsFractionRing 𝓞D D] [Algebra 𝓞D B] [Algebra 𝓞D L] [IsScalarTower 𝓞D D L]
  [IsScalarTower 𝓞D B L]

variable (E 𝓞E : Type*) [Field E] [Algebra E L]
  [IsGaloisGroup (Ideal.inertia Gal(L/K) P) E L] [CommRing 𝓞E]
  [Algebra 𝓞E E] [IsFractionRing 𝓞E E] [Algebra 𝓞E B] [Algebra 𝓞E L] [IsScalarTower 𝓞E E L]
  [IsScalarTower 𝓞E B L] [Algebra 𝓞D 𝓞E] [IsScalarTower 𝓞D 𝓞E B]

variable [IsGalois K L] [IsDedekindDomain A]
  [Module.Finite A B]
  [Algebra A 𝓞D] [IsScalarTower A 𝓞D B] [IsDedekindDomain 𝓞D]
  [Algebra A 𝓞E] [IsScalarTower A 𝓞E B] [IsDedekindDomain 𝓞E]
  [P.IsMaximal]

include A K L D E

private theorem ramificationIdx_and_inertiaDeg_under_of_isDecompositionField :
    (P.under 𝓞E).ramificationIdx 𝓞D = 1 ∧
      (P.under 𝓞E).inertiaDeg 𝓞D = Field.finSepDegree (A ⧸ P.under A) (B ⧸ P) := by
  have : IsDomain B := .of_faithfulSMul B L
  have : FaithfulSMul A B := .of_field_isFractionRing A B K L
  have : FaithfulSMul 𝓞D B := .of_field_isFractionRing 𝓞D B D L
  constructor
  · have : FaithfulSMul 𝓞E B := .of_field_isFractionRing 𝓞E B E L
    have h := ramificationIdx_tower (R := 𝓞D) (P.under 𝓞E) P
    rw [TauCeti.IsDecompositionField.ramificationIdx_eq A K L P D 𝓞D,
      ramificationIdx_eq A K L P E 𝓞E] at h
    exact (right_eq_mul₀ (ramificationIdx_pos A P).ne').mp h
  · have h := inertiaDeg_tower (R := 𝓞D) (P.under 𝓞E) P
    rw [TauCeti.IsDecompositionField.inertiaDeg_eq A K L P D 𝓞D,
      inertiaDeg_eq_finInsepDegree A K L P E 𝓞E,
      inertiaDeg_eq_of_isMaximal (P.under A) P, ← Field.finSepDegree_mul_finInsepDegree] at h
    exact (Nat.eq_of_mul_eq_mul_right
      (NeZero.pos (Field.finInsepDegree (A ⧸ P.under A) (B ⧸ P))) h).symm

/-- Let {lean}`D` and {lean}`E` be the decomposition and inertia fields of {lean}`P` in $`L/K`. Then
{lean}`P.under 𝓞E` has ramification index $`1` over {lean}`P.under 𝓞D`. No separability of the
residue extension is assumed. -/
theorem ramificationIdx_under_eq_one_of_isDecompositionField :
    (P.under 𝓞E).ramificationIdx 𝓞D = 1 :=
  (ramificationIdx_and_inertiaDeg_under_of_isDecompositionField A K L P D 𝓞D E 𝓞E).1

/-- Let {lean}`D` and {lean}`E` be the decomposition and inertia fields of {lean}`P` in $`L/K`. Then
the inertia degree of {lean}`P.under 𝓞E` over {lean}`P.under 𝓞D` is the separable residue degree of
{lean}`P` over {lean}`P.under A`. -/
theorem inertiaDeg_under_eq_finSepDegree_of_isDecompositionField :
    (P.under 𝓞E).inertiaDeg 𝓞D = Field.finSepDegree (A ⧸ P.under A) (B ⧸ P) :=
  (ramificationIdx_and_inertiaDeg_under_of_isDecompositionField A K L P D 𝓞D E 𝓞E).2

/-- Let {lean}`D` and {lean}`E` be the decomposition and inertia fields of {lean}`P` in $`L/K`. When
the residue extension of {lean}`P` over {lean}`P.under A` is separable, the inertia degree of
{lean}`P.under 𝓞E` over {lean}`P.under 𝓞D` is the full inertia degree of {lean}`P` over
{lean}`P.under A`. -/
theorem inertiaDeg_under_eq_of_isDecompositionField
    [Algebra.IsSeparable (A ⧸ P.under A) (B ⧸ P)] :
    (P.under 𝓞E).inertiaDeg 𝓞D = P.inertiaDeg A := by
  rw [inertiaDeg_under_eq_finSepDegree_of_isDecompositionField A K L P D 𝓞D E 𝓞E,
    Field.finSepDegree_eq_finrank_of_isSeparable, inertiaDeg_eq_of_isMaximal (P.under A) P]

end IsInertiaField

end TauCeti
