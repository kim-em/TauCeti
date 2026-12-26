/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.FractionalIdeal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Complements on the ideal class group

Facts about Mathlib's {name}`ClassGroup` of $`R` and its principal-ideal map that Mathlib's own file
does not carry: the generator form of triviality of a class, that a principal fractional ideal has
trivial class, and the class $`[v]` of a height one prime.

## Main definitions

* {forward}`IsDedekindDomain.HeightOneSpectrum.classGroupMk`: the class $`[v]` of a height one prime
  of a Dedekind domain.

## Main results

* {forward}`ClassGroup.mk_eq_one_iff_exists`: a class is trivial exactly when some $`x : K^x`
  generates it. This is Mathlib's {name}`ClassGroup.mk_eq_one_iff` with
  {name}`Submodule.IsPrincipal` traded for the range of {name}`toPrincipalIdeal`, which is the form
  a consumer that wants to _name_ the generator can use.
* {forward}`ClassGroup.mk_toPrincipalIdeal`: a principal fractional ideal has trivial class. This is
  the {tactic}`simp` form of {name}`ClassGroup.mk_eq_one_iff` for the one witness that arises in
  practice, and it holds over any domain.
* {forward}`ClassGroup.mk_num`: an invertible fractional ideal and its integral numerator have the
  same class, over any domain and any choice of fraction field.
* {forward}`TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup`: a Dedekind domain is a
  principal ideal ring exactly when its class group is trivial, with no finiteness of the class
  group assumed.
* {forward}`IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0`: the defining formula for
  $`[v]`, as {name}`ClassGroup.mk0` of the ideal
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`. This needs no fraction field.
* {forward}`IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk`: $`[v]` is the class of
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` seen as an invertible fractional
  ideal of any fraction field $`K`.
* {forward}`ClassGroup.mk0_eq_inv_mk_iff`: a nonzero ideal $`J` has class $`[I]^{-1}` exactly when
  $`J \cdot I` is principal, with the generator delivered as a unit of $`K`.

The two class-triviality results use the hypothesis {name}`IsDomain` on $`R`, since neither is
Dedekind-specific. None of them needs the factorization of a fractional ideal into primes, so this
file does not import it; the results that do live in
{module -checked}`TauCeti.RingTheory.ClassGroup.HeightOneSpectrum`, which every consumer of _those_
pays for and consumers of these do not.

Split out of material adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/FractionalIdeal.lean][FractionalIdeal] at revision
[66889eada51a][EllipticCurves-66889ea], Apache 2.0, by Michael Stoll). Following this repository's
convention for adapted material, the upstream authorship is credited here rather than in the
copyright header.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[FractionalIdeal]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/FractionalIdeal.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

/-- A unit fractional ideal has trivial class exactly when it is principal, with the generator
delivered as a unit of {lean}`K`. This is Mathlib's {name}`ClassGroup.mk_eq_one_iff` with
{name}`Submodule.IsPrincipal` traded for the range of {name}`toPrincipalIdeal`, which is the form a
consumer that wants to _name_ the generator can use. -/
lemma ClassGroup.mk_eq_one_iff_exists {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff, ← MonoidHom.mem_range,
    mem_principal_ideals_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- A principal fractional ideal has trivial ideal class. -/
@[simp]
lemma ClassGroup.mk_toPrincipalIdeal {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 :=
  ClassGroup.mk_eq_one_iff_exists.mpr ⟨x, rfl⟩

-- Extracted from the point-to-class surjectivity argument, adapted from Chris Birkbeck's
-- AINTLIB (`github.com/CBirkbeck/AINTLIB`), `HasseWeil/Pic0/ToClassSurjective.lean`
-- (`dev/hasse-weil @ 513e83879e2f`, Apache-2.0).
/-- Replacing an invertible fractional ideal by its integral numerator does not change its ideal
class. -/
@[simp]
theorem ClassGroup.mk_num {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    let hnum : IsUnit (I.val.num : FractionalIdeal R⁰ K) :=
      FractionalIdeal.isUnit_num_iff.mpr I.isUnit
    ClassGroup.mk K hnum.unit = ClassGroup.mk K I := by
  dsimp only
  let u : Kˣ := (IsLocalization.map_units K I.val.den).unit
  have hnum : (FractionalIdeal.isUnit_num_iff.mpr I.isUnit).unit =
      toPrincipalIdeal R K u * I := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul, coe_toPrincipalIdeal, u]
    exact (FractionalIdeal.den_mul_self_eq_num' R⁰ K I.val).symm
  rw [hnum, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- *A Dedekind domain is a principal ideal ring exactly when its class group is trivial.* Mathlib's
{name}`card_classGroup_eq_one_iff` is the same statement with the class number, and needs a
{name}`Fintype` instance on the class group that this form does not ask for. -/
theorem TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup :
    IsPrincipalIdealRing R ↔ Subsingleton (ClassGroup R) := by
  refine ⟨fun _ ↦ Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := R)).le,
    fun _ ↦ ?_⟩
  have := Fintype.ofFinite (ClassGroup R)
  exact card_classGroup_eq_one_iff.mp
    (Fintype.card_eq_one_iff.mpr ⟨1, fun _ ↦ Subsingleton.elim _ _⟩)

/-- The class of a height one prime {lean}`v` in the ideal class group of {lean}`R`. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.classGroupMk (v : HeightOneSpectrum R) :
    ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

-- Deliberately not `@[simp]`: the statements that matter here are phrased in the folded form,
-- and in `HeightOneSpectrum.classGroupMk '' T` the occurrence is unapplied, so `simp` could not
-- unfold it there anyway — tagging this would only leave goals in mixed normal forms.
/-- The class of {lean}`v` is the class of the nonzero ideal {lean}`v.asIdeal`. -/
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0 (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  -- Not `rfl`: a `public section` leaves the body of `classGroupMk` unexposed, so the equation
  -- has to come from the definition's own equation lemma.
  simp only [IsDedekindDomain.HeightOneSpectrum.classGroupMk]

/-- The class of {lean}`v` is the class of {lean}`v.asIdeal` viewed as an invertible fractional
ideal of a fraction field {lean}`K`. -/
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk K (Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) := by
  rw [classGroupMk_eq_mk0, ← ClassGroup.mk_mk0 K]
  exact congrArg _ (Units.ext (FractionalIdeal.coe_mk0 K _))

/-- A nonzero ideal {lean}`J` lies in the inverse class {lean}`(ClassGroup.mk K I)⁻¹` exactly when
$`J \cdot I` is the principal fractional ideal generated by some $`x : K^x`. -/
lemma ClassGroup.mk0_eq_inv_mk_iff {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : (FractionalIdeal R⁰ K)ˣ) (J : (Ideal R)⁰) :
    ClassGroup.mk0 J = (ClassGroup.mk K I)⁻¹ ↔
      ∃ x : Kˣ, (J : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ (x : K) := by
  rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul, ClassGroup.mk_eq_one_iff_exists]
  simp only [Units.ext_iff, Units.val_mul, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, eq_comm]

/-- The ideal class {lean}`ClassGroup.mk0 ⟨I, hI⟩` has finite order in {lean}`ClassGroup R` if and
only if some positive power $`I^n` is principal. -/
theorem ClassGroup.isOfFinOrder_mk0_iff_exists_pow_isPrincipal {I : Ideal R}
    (hI : I ∈ (Ideal R)⁰) :
    IsOfFinOrder (ClassGroup.mk0 ⟨I, hI⟩) ↔ ∃ n : ℕ, 0 < n ∧ (I ^ n).IsPrincipal := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ ClassGroup.mk0_pow_eq_one_iff hI n

end
