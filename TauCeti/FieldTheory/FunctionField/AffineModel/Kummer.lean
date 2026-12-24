/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.AffineModel.Extension
public import TauCeti.RingTheory.DedekindDomain.KummerDedekind
import scripts.DocRoles

set_option doc.verso true

/-!
# Kummer's theorem at an affine model: the places over a place, exactly

Let $`F' / k'` be a finite extension of an extension of fields $`F / k`, let $`R` be an affine model
of $`F / k` and let $`S` be a module-finite affine model of $`F' / k'` over $`R`, as in
{module}`TauCeti.FieldTheory.FunctionField.AffineModel.Extension`. Let $`y : S` and let
$`\mathfrak{p}` be a height one prime of $`R` *prime to the conductor* of $`R[y]` in $`S` —
Stichtenoth's monogenicity hypothesis $`\mathcal{O}'_P = \mathcal{O}_P[y]`, in the form that only
asks for it after localizing at $`\mathfrak{p}`. Then the factorization

$`\varphi \equiv \prod_i \gamma_i^{\varepsilon_i} \pmod{\mathfrak{p}}`, $`\varphi` the minimal
polynomial of $`y` over $`R`,

determines the places of $`F' / k'` over the place of $`\mathfrak{p}` completely: they are in
bijection with the monic irreducible factors $`\gamma_i`, and the place attached to $`\gamma_i` has
relative degree $`\deg \gamma_i` and ramification index $`\varepsilon_i`. This is Stichtenoth,
_Algebraic Function Fields and Codes_, 2nd ed., Corollary 3.3.8. Theorem 3.3.7, in
{module -checked}`TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer`, only bounds the
splitting of a place without the monogenicity hypothesis: it neither computes the ramification
indices nor rules out further places over $`P`. That file also derives the form of Corollary 3.3.8
at an arbitrary place,
{name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer")}`TauCeti.Place.restrictEquivNormalizedFactors`,
by applying this one to the local model $`\mathcal{O}_P \subseteq \mathcal{O}'_P`.

The proof is the affine-model dictionary of
{module}`TauCeti.FieldTheory.FunctionField.AffineModel.Extension` — the places over the place of
$`\mathfrak{p}` are the primes of $`S` over $`\mathfrak{p}`, with $`e` the ramification index and
$`f` the residue degree of the centre — composed with the Kummer–Dedekind criterion of
{module}`TauCeti.RingTheory.DedekindDomain.KummerDedekind`. Nothing about function fields enters
beyond that dictionary; in particular no hypothesis on $`k`, $`k'` or the constant fields is needed.

The polynomial being factored is Stichtenoth's $`\varphi`: $`R` is integrally closed with fraction
field $`F`, so $`\operatorname{minpoly}(R, y)` maps to $`\operatorname{minpoly}(F, y)` under
$`R \to F`, by Mathlib's {name}`minpoly.isIntegrallyClosed_eq_field_fractions`. The conductor
hypothesis holds at every prime as soon as $`S = R[y]`, since then the conductor is the unit ideal
by Mathlib's {name}`conductor_eq_top_of_adjoin_eq_top`.

The places of $`F' / k'` outside the finite chart of $`S` are reached, as always, by running the
same statement at a second model, exactly as for the fundamental identity.

## Main definitions

* {forward}`TauCeti.Place.restrictOfPrimeEquivNormalizedFactors`: the places of $`F' / k'` over the
  place of $`\mathfrak{p}`, in bijection with the normalized irreducible factors of
  $`\operatorname{minpoly}(R, y)` modulo $`\mathfrak{p}`.

## Main results

* {forward}`TauCeti.Place.restrictOfPrimeEquivNormalizedFactors_symm_apply_coe_eq_ofPrime`: the
  place attached to the class of a lift $`Q` is the place of the prime
  $`\operatorname{span}(\mathfrak{p} S \cup \{Q(y)\})` of $`S`.
* {forward}`TauCeti.Place.valuation_restrictOfPrimeEquivNormalizedFactors_symm_apply_lt_one`: the
  place attached to a factor is a zero of that factor evaluated at $`y`.
* {forward}`TauCeti.Place.relativeDegree_restrictOfPrimeEquivNormalizedFactors_symm_apply`: the
  relative degree of the place attached to a factor is the degree of that factor.
* {forward}`TauCeti.Place.ramificationIdx_restrictOfPrimeEquivNormalizedFactors_symm_apply`: its
  ramification index is the multiplicity of that factor.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Corollary 3.3.8.
-/

public section

open IsDedekindDomain Polynomial UniqueFactorizationMonoid

namespace TauCeti

namespace Place

universe u u' v v' w w'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable {S : Type w'} [CommRing S] [IsDedekindDomain S] [Algebra S F'] [IsFractionRing S F']
variable [Algebra R S] [Algebra R F'] [IsScalarTower R S F'] [IsScalarTower R F F']
variable [Algebra.IsIntegral F F']
variable [Algebra k R] [IsScalarTower k R F] [Algebra k' S] [IsScalarTower k' S F']
variable [Module.Finite R S]
variable (k F) (𝔭 : HeightOneSpectrum R) {y : S}

attribute [local instance] Ideal.Quotient.field

variable (hy : (conductor R y).comap (algebraMap R S) ⊔ 𝔭.asIdeal = ⊤) (hy' : IsIntegral R y)

include hy hy'

open scoped Classical in
/-- *Kummer's theorem* (Stichtenoth, Corollary 3.3.8): when the height one prime {lean}`𝔭` of the
model {lean}`R` is prime to the conductor of $`R[y]` in the model {lean}`S`, the places of
$`F' / k'` lying over the place of {lean}`𝔭` are exactly the normalized irreducible factors of
{lean}`minpoly R y` modulo {lean}`𝔭`. -/
noncomputable def restrictOfPrimeEquivNormalizedFactors :
    {P' : Place k' F' // P'.restrict k F = ofPrime k F 𝔭} ≃
      {d : (R ⧸ 𝔭.asIdeal)[X] |
        d ∈ normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))} :=
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  (restrictOfPrimeEquivPrimesOver k F 𝔭).trans
    (KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk 𝔭.isMaximal 𝔭.ne_bot hy hy')

open scoped Classical in
/-- The prime of {lean}`S` over {lean}`𝔭` that the Kummer–Dedekind correspondence attaches to a
normalized irreducible factor {lean}`d` of {lean}`minpoly R y` modulo {lean}`𝔭`, as a height one
prime. -/
private noncomputable def primeOfFactor {d : (R ⧸ 𝔭.asIdeal)[X]}
    (hd : d ∈ normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    HeightOneSpectrum S :=
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  ⟨_, ((KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
      𝔭.isMaximal 𝔭.ne_bot hy hy').symm ⟨d, hd⟩).property.1,
    Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot
      ((KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
        𝔭.isMaximal 𝔭.ne_bot hy hy').symm ⟨d, hd⟩).property⟩

open scoped Classical in
/-- The place attached to a factor is the place of the prime attached to it. -/
private theorem coe_restrictOfPrimeEquivNormalizedFactors_symm_apply {d : (R ⧸ 𝔭.asIdeal)[X]}
    (hd : d ∈ normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    ((restrictOfPrimeEquivNormalizedFactors (k' := k') (F' := F') k F 𝔭 hy hy').symm ⟨d, hd⟩).val =
      ofPrime k' F' (primeOfFactor (F' := F') F 𝔭 hy hy' hd) :=
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  restrictOfPrimeEquivPrimesOver_symm_apply_coe k F 𝔭 (primeOfFactor (F' := F') F 𝔭 hy hy' hd)
    ((KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
      𝔭.isMaximal 𝔭.ne_bot hy hy').symm ⟨d, hd⟩).property

omit [IsFractionRing S F'] [Algebra.IsIntegral F F'] [Module.Finite R S] in
open scoped Classical in
/-- The prime attached to the class of a lift {lean}`Q` is $`\mathfrak{p} S` together with $`Q(y)`.
-/
private theorem asIdeal_primeOfFactor {Q : R[X]}
    (hQ : Q.map (Ideal.Quotient.mk 𝔭.asIdeal) ∈
      normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    (primeOfFactor (F' := F') F 𝔭 hy hy' hQ).asIdeal =
      Ideal.span (𝔭.asIdeal.map (algebraMap R S) ∪ {aeval y Q}) :=
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk_symm_apply_coe
    𝔭.isMaximal 𝔭.ne_bot hy hy' hQ

open scoped Classical in
/-- *The place attached to a Kummer factor, explicitly*: for {lean}`Q` a lift of a normalized
irreducible factor of {lean}`minpoly R y` modulo {lean}`𝔭`, the place of $`F' / k'` attached to that
factor is the place of the prime of {lean}`S` spanned by $`\mathfrak{p} S` together with $`Q(y)`. -/
theorem restrictOfPrimeEquivNormalizedFactors_symm_apply_coe_eq_ofPrime {Q : R[X]}
    (hQ : Q.map (Ideal.Quotient.mk 𝔭.asIdeal) ∈
      normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal)))
    (𝔓 : HeightOneSpectrum S)
    (h𝔓 : 𝔓.asIdeal = Ideal.span (𝔭.asIdeal.map (algebraMap R S) ∪ {aeval y Q})) :
    ((restrictOfPrimeEquivNormalizedFactors (k' := k') (F' := F') k F 𝔭 hy hy').symm
        ⟨Q.map (Ideal.Quotient.mk 𝔭.asIdeal), hQ⟩).val = ofPrime k' F' 𝔓 := by
  have h : primeOfFactor (F' := F') F 𝔭 hy hy' hQ = 𝔓 :=
    HeightOneSpectrum.ext ((asIdeal_primeOfFactor F 𝔭 hy hy' hQ).trans h𝔓.symm)
  rw [coe_restrictOfPrimeEquivNormalizedFactors_symm_apply, h]

open scoped Classical in
/-- *The place attached to a Kummer factor is the one where that factor vanishes*: for {lean}`Q` a
lift of a normalized irreducible factor of {lean}`minpoly R y` modulo {lean}`𝔭`, the place of
$`F' / k'` attached to that factor has a zero at $`Q(y)`. Since distinct factors give distinct
places, this identifies the bijection concretely. -/
theorem valuation_restrictOfPrimeEquivNormalizedFactors_symm_apply_lt_one {Q : R[X]}
    (hQ : Q.map (Ideal.Quotient.mk 𝔭.asIdeal) ∈
      normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    ((restrictOfPrimeEquivNormalizedFactors (k' := k') (F' := F') k F 𝔭 hy hy').symm
        ⟨Q.map (Ideal.Quotient.mk 𝔭.asIdeal), hQ⟩).val.valuation
      (algebraMap S F' (aeval y Q)) < 1 := by
  rw [coe_restrictOfPrimeEquivNormalizedFactors_symm_apply, valuation_ofPrime_algebraMap_lt_one_iff,
    asIdeal_primeOfFactor]
  exact Ideal.subset_span (by simp)

open scoped Classical in
/-- *The relative degree of a Kummer factor is its degree* (Stichtenoth, Corollary 3.3.8): the place
of $`F' / k'` over the place of {lean}`𝔭` attached to a normalized irreducible factor {lean}`d` of
{lean}`minpoly R y` modulo {lean}`𝔭` has relative degree {lean}`d.natDegree`. -/
theorem relativeDegree_restrictOfPrimeEquivNormalizedFactors_symm_apply {d : (R ⧸ 𝔭.asIdeal)[X]}
    (hd : d ∈ normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    relativeDegree k F
        ((restrictOfPrimeEquivNormalizedFactors (k' := k') (F' := F') k F 𝔭 hy hy').symm
          ⟨d, hd⟩).val =
      d.natDegree := by
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  rw [coe_restrictOfPrimeEquivNormalizedFactors_symm_apply, relativeDegree_ofPrime (R := R) k F]
  exact KummerDedekind.inertiaDeg_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
    𝔭.isMaximal 𝔭.ne_bot hy hy' hd

open scoped Classical in
/-- *The ramification index of a Kummer factor is its multiplicity* (Stichtenoth, Corollary 3.3.8):
the place of $`F' / k'` over the place of {lean}`𝔭` attached to a normalized irreducible factor
{lean}`d` of {lean}`minpoly R y` modulo {lean}`𝔭` has ramification index the multiplicity of
{lean}`d` in {lean}`minpoly R y` modulo {lean}`𝔭`. -/
theorem ramificationIdx_restrictOfPrimeEquivNormalizedFactors_symm_apply {d : (R ⧸ 𝔭.asIdeal)[X]}
    (hd : d ∈ normalizedFactors ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal))) :
    ramificationIdx F
        ((restrictOfPrimeEquivNormalizedFactors (k' := k') (F' := F') k F 𝔭 hy hy').symm
          ⟨d, hd⟩).val =
      multiplicity d ((minpoly R y).map (Ideal.Quotient.mk 𝔭.asIdeal)) := by
  have := FaithfulSMul.of_field_isFractionRing R S F F'
  rw [coe_restrictOfPrimeEquivNormalizedFactors_symm_apply, ramificationIdx_ofPrime (R := R) k F]
  exact KummerDedekind.ramificationIdx_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
    𝔭.isMaximal 𝔭.ne_bot hy hy' hd

end Place

end TauCeti
