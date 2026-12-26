/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.RingTheory.Localization.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal ideals of the semilocalization over a prime

Let $`S` be an $`R`-algebra, $`p` a prime ideal of $`R`, $`R_p` the localization of $`R` at $`p` and
$`S_p` the localization of $`S` at the image of $`R \setminus p`. When $`S_p` is integral over
$`R_p`, the maximal ideals of $`S_p` are the primes of $`S` over $`p`: $`m \mapsto m \cap S`, with
inverse $`q \mapsto q S_p` ({forward}`IsLocalization.AtPrime.maximalSpectrumEquivPrimesOver`).
Mathlib's {name}`IsDedekindDomain.primesOverEquivPrimesOver` is the same bijection for Dedekind
domains, with the maximal ideals of $`S_p` described as the primes over the maximal ideal of $`R_p`.

For $`S` finite over $`R`, $`S_p` is the semilocal ring of $`S` over $`p`, and this is the
correspondence between its maximal ideals and the points of the fibre over $`p`.

Suppose that among the ideals of $`S` contracting into $`p` there is a greatest one $`q`, for
instance when $`S` is a valuation ring and the kernel of $`R \to S` lies in $`p`
({name (scope := "TauCeti.RingTheory.Valuation.Ideal.Map")}`Ideal.exists_isGreatest_comap_le`). Then
$`S_p` is the localization of $`S` at $`q`
({forward}`IsLocalization.isLocalization_atPrime_of_isGreatest_comap_le`); in particular so is
$`S \otimes_{R} R_p`
({forward}`IsLocalization.isLocalization_atPrime_tensorProduct_of_isGreatest_comap_le`).
-/

public section

open Algebra Ideal IsLocalRing

namespace IsLocalization.AtPrime

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
  (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p]
  (Sₚ : Type*) [CommRing Sₚ] [Algebra S Sₚ] [IsLocalization (algebraMapSubmonoid S p.primeCompl) Sₚ]
  [Algebra Rₚ Sₚ] [Algebra R Sₚ] [IsScalarTower R S Sₚ] [IsScalarTower R Rₚ Sₚ]
  [Algebra.IsIntegral Rₚ Sₚ]

include Rₚ in
/-- For {lean}`Sₚ` integral over {lean}`Rₚ`, the maximal ideals of the semilocalization {lean}`Sₚ`
of {lean}`S` over {lean}`p` are the primes of {lean}`S` over {lean}`p`: $`m \mapsto m \cap S`, with
inverse $`q \mapsto q S_p`. -/
noncomputable def maximalSpectrumEquivPrimesOver : MaximalSpectrum Sₚ ≃ p.primesOver S where
  toFun m :=
    have := IsLocalization.AtPrime.isLocalRing Rₚ p
    have : m.asIdeal.LiesOver (maximalIdeal Rₚ) := (mem_primesOver_of_isPrime Rₚ Sₚ).2
    have := liesOver_comap_of_liesOver (S := S) p Rₚ m.asIdeal
    ⟨m.asIdeal.comap (algebraMap S Sₚ), inferInstance, inferInstance⟩
  invFun q :=
    have := IsLocalization.AtPrime.isLocalRing Rₚ p
    have := isPrime_map_of_liesOver S p Sₚ q.val
    have := liesOver_map_of_liesOver p Rₚ Sₚ q.val
    ⟨q.val.map (algebraMap S Sₚ),
      Ideal.IsMaximal.of_liesOver_isMaximal (q.val.map (algebraMap S Sₚ)) (maximalIdeal Rₚ)⟩
  left_inv m := MaximalSpectrum.ext <|
    IsLocalization.map_under (algebraMapSubmonoid S p.primeCompl) Sₚ m.asIdeal
  right_inv q := Subtype.ext <|
    IsLocalization.under_map_of_isPrime_disjoint _ Sₚ inferInstance
      (Ideal.disjoint_primeCompl_of_liesOver q.val p)

@[simp]
theorem coe_maximalSpectrumEquivPrimesOver_apply (m : MaximalSpectrum Sₚ) :
    (maximalSpectrumEquivPrimesOver p Rₚ Sₚ m).val = m.asIdeal.comap (algebraMap S Sₚ) :=
  (rfl)

@[simp]
theorem maximalSpectrumEquivPrimesOver_symm_apply_asIdeal (q : p.primesOver S) :
    ((maximalSpectrumEquivPrimesOver p Rₚ Sₚ).symm q).asIdeal = q.val.map (algebraMap S Sₚ) :=
  (rfl)

end IsLocalization.AtPrime

namespace IsLocalization

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {p : Ideal R} [p.IsPrime]
  {q : Ideal B} [q.IsPrime]

/-- Let {lean}`B` be an algebra over {lean}`R`, {lean}`p` a prime of {lean}`R` and {lean}`q` the
greatest ideal of {lean}`B` contracting into {lean}`p` (which is prime by
{name (scope := "TauCeti.RingTheory.Ideal.Maps")}`Ideal.isPrime_of_isGreatest_comap_le`). Then a
localization of {lean}`B` at the image of $`R \setminus p` is a localization of {lean}`B` at
{lean}`q`. -/
theorem isLocalization_atPrime_of_isGreatest_comap_le
    (hq : IsGreatest {J : Ideal B | J.comap (algebraMap R B) ≤ p} q) (S : Type*) [CommRing S]
    [Algebra B S] [IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) S] :
    IsLocalization.AtPrime S q := by
  refine of_le (Algebra.algebraMapSubmonoid B p.primeCompl) _
    (fun t ht htq ↦ Set.disjoint_left.mp (Ideal.disjoint_map_primeCompl_iff_comap_le.mpr hq.1)
      htq ht) fun w hw ↦ ?_
  -- Otherwise `w` lies in a maximal ideal of `S`, whose contraction to `B` is an ideal disjoint
  -- from the image of `R \ p`, hence contained in `q`.
  by_contra hu
  obtain ⟨M, hM, hwM⟩ := exists_max_ideal_of_mem_nonunits hu
  have hdisj := ((isPrime_iff_isPrime_disjoint (Algebra.algebraMapSubmonoid B p.primeCompl) S
    M).mp hM.isPrime).2.symm
  exact hw (hq.2 (Ideal.disjoint_map_primeCompl_iff_comap_le.mp hdisj) hwM)

/-- Let {lean}`B` be an algebra over {lean}`R`, {lean}`p` a prime of {lean}`R` and {lean}`q` the
greatest ideal of {lean}`B` contracting into {lean}`p`. Then $`B \otimes_{R} R_p` is a localization
of {lean}`B` at {lean}`q`. -/
theorem isLocalization_atPrime_tensorProduct_of_isGreatest_comap_le
    (hq : IsGreatest {J : Ideal B | J.comap (algebraMap R B) ≤ p} q) :
    IsLocalization.AtPrime (TensorProduct R B (Localization.AtPrime p)) q :=
  isLocalization_atPrime_of_isGreatest_comap_le hq _

end IsLocalization
