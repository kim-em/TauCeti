/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuation rings separated for a principal adic topology

Let $`R` be a valuation ring and $`\varpi \in R`. If $`R` is separated for the $`\varpi`-adic
topology, then $`\varpi` behaves like a uniformiser for divisibility: every nonzero element divides
a power of $`\varpi`. Consequently a module on which $`\varpi` acts injectively has no torsion at
all, and when $`R` is a domain with $`\varpi \ne 0` any fraction ring of $`R` is already the
localisation $`R[1/\varpi]`. Over the valuation ring of a complete rank-one valued field, this is
what identifies flatness with the absence of $`\varpi`-torsion for the admissible algebras of
Bosch–Lütkebohmert.

## Main results

* {forward}`TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff`: in a valuation ring that is
  separated for the $`\varpi`-adic topology, every nonzero element divides a power of $`\varpi`.
* {forward}`TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing`: over a
  $`\varpi`-adically separated valuation domain with $`\varpi \ne 0`, any fraction ring is the
  localisation away from $`\varpi`.
* {forward}`IsSMulRegular.of_isHausdorff`: over such a ring, a module on which $`\varpi` is regular
  is torsion-free.
* {forward}`IsRegular.noZeroDivisors_of_isHausdorff`: a {name}`PreValuationRing` that is
  $`t`-adically Hausdorff for a regular element $`t` has no zero divisors.

## References

* S. Bosch and W. Lütkebohmert, _Formal and rigid geometry. I. Rigid spaces_, Math. Ann. 295
  (1993), §1.
-/

public section

/-- In a valuation ring that is separated for the {lean}`ϖ`-adic topology, every nonzero element
divides some power of {lean}`ϖ`: otherwise it would lie in every $`\varpi^n R`. -/
theorem TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff {R : Type*} [CommRing R]
    [PreValuationRing R] {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {a : R} (ha : a ≠ 0) :
    ∃ n : ℕ, a ∣ ϖ ^ n := by
  by_contra! h
  refine ha (IsHausdorff.haus (I := Ideal.span {ϖ}) inferInstance a fun n ↦ ?_)
  rcases ValuationRing.dvd_total a (ϖ ^ n) with hdvd | hdvd
  · exact absurd hdvd (h n)
  · rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr hdvd

/-- Over a {lean}`ϖ`-adically separated valuation domain with $`\varpi \ne 0`, any fraction ring is
already the localisation away from {lean}`ϖ`, since every nonzero element divides a power of
{lean}`ϖ`. -/
theorem TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing {R : Type*} [CommRing R]
    [IsDomain R] [PreValuationRing R] {ϖ : R} (hϖ : ϖ ≠ 0) [IsHausdorff (Ideal.span {ϖ}) R]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    IsLocalization.Away ϖ K :=
  (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers ϖ) (nonZeroDivisors R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hϖ) fun _ hx ↦
      have ⟨n, hn⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := ϖ)
        (nonZeroDivisors.ne_zero hx)
      ⟨ϖ ^ n, pow_mem (Submonoid.mem_powers ϖ) n, hn⟩).mpr inferInstance

/-- Over a valuation ring that is separated for the {lean}`ϖ`-adic topology, a module on which
{lean}`ϖ` acts injectively has no torsion: multiplication by every nonzero scalar is injective. -/
theorem IsSMulRegular.of_isHausdorff {R M : Type*} [CommRing R] [PreValuationRing R]
    [AddCommGroup M] [Module R M] {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R]
    (hϖ : IsSMulRegular M ϖ) {a : R} (ha : a ≠ 0) : IsSMulRegular M a := by
  obtain ⟨n, b, hb⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := ϖ) ha
  have h := hϖ.pow n
  rw [hb, mul_comm] at h
  exact h.of_mul

/-- A {name}`PreValuationRing` that is {lean}`t`-adically Hausdorff for a regular element {lean}`t`
has no zero divisors. -/
theorem IsRegular.noZeroDivisors_of_isHausdorff {R : Type*} [CommRing R] [PreValuationRing R]
    {t : R} [IsHausdorff (Ideal.span {t}) R] (ht : IsRegular t) : NoZeroDivisors R :=
  ⟨fun {x y} hxy ↦ or_iff_not_imp_left.mpr fun hx ↦
    IsSMulRegular.of_isHausdorff ht.left.isSMulRegular hx (by simpa [smul_eq_mul] using hxy)⟩
