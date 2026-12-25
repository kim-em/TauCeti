/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.LocalProperties.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Rings of integers are étale over $`\mathbb{Z}` away from the discriminant

Let $`K` be a number field with ring of integers $`\mathcal{O}` and let $`\Delta` be an integer such
that every rational prime dividing {name}`NumberField.discr` of $`K` divides $`\Delta`. Then every
localization $`R` of $`\mathcal{O}` away from $`\Delta` is étale over $`\mathbb{Z}`. For instance,
$`\mathcal{O}[1/\Delta]` is étale over $`\mathbb{Z}` whenever
$`\operatorname{discr}(K) \mid \Delta`. Over $`\mathbb{Z}[1/\Delta]` the same ring is étale, and for
$`\Delta \ne 0` it has rank $`[K : \mathbb{Q}]`.

Primes dividing $`\Delta` are units in $`R`, so the fibres of $`\mathbb{Z} \to R` over them are
empty, while every prime of $`\mathcal{O}` not containing $`\Delta` is unramified over $`\mathbb{Z}`
by the discriminant criterion {name}`NumberField.not_dvd_discr_iff_forall_mem`. Only the radical of
$`\operatorname{discr}(K)` matters, and $`\Delta = 0` is allowed (then $`R` is the zero ring).

These rings $`\mathcal{O}[1/\Delta]` are the coefficient rings of the Habiro ring of a number field.

## Main results

* {forward}`NumberField.isUnramifiedAt_of_notMem_of_prime_dvd`: a prime of $`\mathcal{O}` not
  containing $`\Delta` is unramified over $`\mathbb{Z}` when every prime factor of
  $`\operatorname{discr}(K)` divides $`\Delta`.
* {forward}`NumberField.formallyUnramified_localization_away_of_prime_dvd`: a localization of
  $`\mathcal{O}` away from $`\Delta` is formally unramified over $`\mathbb{Z}` under the same
  hypothesis.
* {forward}`NumberField.etale_localization_away_of_prime_dvd`: under the same hypothesis it is
  étale.
* {forward}`NumberField.etale_localization_away_of_discr_dvd`: it is étale when
  $`\operatorname{discr}(K) \mid \Delta`.
* {forward}`NumberField.etale_localizationLocalization_of_prime_dvd`,
  {forward}`NumberField.etale_localizationLocalization_of_discr_dvd`: under the same hypotheses it
  is étale over any localization $`A` of $`\mathbb{Z}` away from $`\Delta`.
* {forward}`NumberField.finrank_localizationLocalization`: for $`\Delta \ne 0` its rank over $`A` is
  $`[K : \mathbb{Q}]`.

## References

* Stavros Garoufalidis, Peter Scholze, Campbell Wheeler and Don Zagier,
  _The Habiro ring of a number field_, arXiv:2412.04241v2, §1.4, Definition 1.1.
* Ferdinand Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782v2, §2.2,
  Corollary 2.13.
-/

public section

namespace NumberField

variable {K 𝒪 R : Type*} [Field K] [NumberField K] [CommRing 𝒪] [Algebra 𝒪 K]
  [IsIntegralClosure 𝒪 ℤ K] [CommRing R] [Algebra 𝒪 R] [Algebra ℤ R]

variable (K 𝒪) in
/-- A prime of {lean}`𝒪` that does not contain the integer {lean}`Δ` is unramified over
$`\mathbb{Z}`, provided every rational prime dividing {lean}`discr K` divides {lean}`Δ`. -/
theorem isUnramifiedAt_of_notMem_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) (q : Ideal 𝒪) [q.IsPrime]
    (hq : algebraMap ℤ 𝒪 Δ ∉ q) : Algebra.IsUnramifiedAt ℤ q := by
  have := (IsIntegralClosure.algebraMap_injective 𝒪 ℤ K).isDomain
  have := IsIntegralClosure.isIntegral_algebra ℤ (A := 𝒪) K
  have := CharZero.of_module (R := 𝒪) K
  rcases eq_or_ne q ⊥ with rfl | hq₀
  · exact Algebra.isUnramifiedAt_bot
  -- `q` lies over a nonzero prime `(p)` of `ℤ`, and `p ∤ discr K` since `p ∤ Δ`.
  have hu : q.under ℤ ≠ ⊥ := Ideal.under_ne_bot ℤ hq₀
  set p := Submodule.IsPrincipal.generator (q.under ℤ)
  have hp : Prime p := Submodule.IsPrincipal.prime_generator_of_isPrime _ hu
  have hpq : algebraMap ℤ 𝒪 p ∈ q := Submodule.IsPrincipal.generator_mem (q.under ℤ)
  have hpd : ¬ p ∣ discr K := fun h ↦ hq <| by
    obtain ⟨c, hc⟩ := hΔ p hp h
    rw [hc, map_mul]
    exact q.mul_mem_right _ hpq
  exact (not_dvd_discr_iff_forall_mem K 𝒪 hp).mp hpd q inferInstance hpq

variable (K 𝒪) in
/-- *A ring of integers is formally unramified over $`\mathbb{Z}` away from its discriminant.* If
every rational prime dividing {lean}`discr K` divides {lean}`Δ`, then every localization of
{lean}`𝒪` away from {lean}`Δ` is formally unramified over $`\mathbb{Z}`. -/
theorem formallyUnramified_localization_away_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.FormallyUnramified ℤ R := by
  -- There is only one `ℤ`-algebra structure on `R`; use the canonical one.
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have : Algebra.FormallyUnramified ℤ (Localization.Away (algebraMap ℤ 𝒪 Δ)) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp fun q hq ↦
      isUnramifiedAt_of_notMem_of_prime_dvd K 𝒪 hΔ q.asIdeal hq
  exact .of_equiv ((IsLocalization.algEquiv (.powers (algebraMap ℤ 𝒪 Δ))
    (Localization.Away (algebraMap ℤ 𝒪 Δ)) R).restrictScalars ℤ)

variable (K 𝒪) in
/-- *A ring of integers is étale over $`\mathbb{Z}` away from its discriminant.* If every rational
prime dividing {lean}`discr K` divides {lean}`Δ`, then every localization of {lean}`𝒪` away from
{lean}`Δ` is étale over $`\mathbb{Z}`. Only the prime factors of {lean}`discr K` matter, not their
multiplicities. -/
theorem etale_localization_away_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] :
    Algebra.Etale ℤ R := by
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have := formallyUnramified_localization_away_of_prime_dvd K 𝒪 hΔ (R := R)
  have := IsIntegralClosure.finite ℤ ℚ K 𝒪
  have := IsIntegralClosure.module_free ℤ ℚ K 𝒪
  have : Module.Flat 𝒪 R := IsLocalization.flat _ (.powers (algebraMap ℤ 𝒪 Δ))
  have : Module.Flat ℤ R := .trans ℤ 𝒪 R
  have : Algebra.FinitePresentation ℤ 𝒪 := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FinitePresentation 𝒪 R :=
    IsLocalization.Away.finitePresentation (algebraMap ℤ 𝒪 Δ)
  have : Algebra.FinitePresentation ℤ R := .trans ℤ 𝒪 R
  exact .of_formallyUnramified_of_flat

variable (K 𝒪) in
/-- *A ring of integers with its discriminant inverted is étale over $`\mathbb{Z}`.* If
{lean}`discr K ∣ Δ`, then every localization of {lean}`𝒪` away from {lean}`Δ` is étale over
$`\mathbb{Z}`. -/
theorem etale_localization_away_of_discr_dvd {Δ : ℤ} (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale ℤ R :=
  etale_localization_away_of_prime_dvd K 𝒪 fun _ _ hp ↦ hp.trans hΔ

/-! ### Over $`\mathbb{Z}[1/\Delta]` -/

section LocalizationLocalization

omit [Algebra ℤ R]

variable {A : Type*} [CommRing A] [Algebra ℤ A] [Algebra A R]

variable (K 𝒪) in
/-- *A ring of integers is étale over $`\mathbb{Z}[1/\Delta]` away from its discriminant.* If every
rational prime dividing {lean}`discr K` divides {lean}`Δ`, then every localization of {lean}`𝒪` away
from {lean}`Δ` is étale over every localization {lean}`A` of $`\mathbb{Z}` away from {lean}`Δ`. -/
theorem etale_localizationLocalization_of_prime_dvd {Δ : ℤ}
    (hΔ : ∀ p : ℤ, Prime p → p ∣ discr K → p ∣ Δ) [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale A R := by
  -- There is only one `ℤ`-algebra structure on `A`; use the canonical one.
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := etale_localization_away_of_prime_dvd K 𝒪 hΔ (R := R)
  have := Algebra.Etale.of_isLocalizationAway (A := A) Δ
  exact .of_restrictScalars ℤ A R

variable (K 𝒪) in
/-- *A ring of integers with its discriminant inverted is étale over $`\mathbb{Z}[1/\Delta]`.* If
{lean}`discr K ∣ Δ`, then every localization of {lean}`𝒪` away from {lean}`Δ` is étale over every
localization of $`\mathbb{Z}` away from {lean}`Δ`. -/
theorem etale_localizationLocalization_of_discr_dvd {Δ : ℤ} (hΔ : discr K ∣ Δ)
    [IsLocalization.Away Δ A] [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Algebra.Etale A R :=
  etale_localizationLocalization_of_prime_dvd K 𝒪 fun _ _ hp ↦ hp.trans hΔ

variable (K 𝒪) in
/-- For a nonzero integer {lean}`Δ`, a localization of {lean}`𝒪` away from {lean}`Δ` has rank
$`[K : \mathbb{Q}]` over a localization of $`\mathbb{Z}` away from {lean}`Δ`. -/
theorem finrank_localizationLocalization {Δ : ℤ} (hΔ : Δ ≠ 0) [IsLocalization.Away Δ A]
    [IsLocalization.Away (algebraMap ℤ 𝒪 Δ) R] : Module.finrank A R = Module.finrank ℚ K := by
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have := IsIntegralClosure.module_free ℤ ℚ K 𝒪
  have : Nontrivial A :=
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hΔ)).nontrivial
  rw [Module.finrank_of_isLocalizedModule_of_free A (.powers Δ)
    (IsScalarTower.toAlgHom ℤ 𝒪 R).toLinearMap, IsIntegralClosure.rank ℤ ℚ K 𝒪]

end LocalizationLocalization

end NumberField
