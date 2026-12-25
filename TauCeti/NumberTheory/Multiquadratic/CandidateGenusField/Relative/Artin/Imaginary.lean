/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Artin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Artin reciprocity for the imaginary quadratic genus field

For negative squarefree $`d`, put $`K = \mathbb{Q}(\sqrt{d})` and let $`K_{\mathrm{gen}}` be the
prime-discriminant compositum, which is the genus field of $`K`
({name (scope := "TauCeti.NumberTheory.Multiquadratic.GenusField")}`TauCeti.Multiquadratic.isGenusField_candidateGenusField`).
Since $`K` is totally complex, its narrow and ordinary class groups agree, and the genus-field
isomorphism takes the classical form
{name (full := TauCeti.Multiquadratic.autCandidateGenusFieldEquivElementaryTwoQuotient)}`autCandidateGenusFieldEquivElementaryTwoQuotient`,
a multiplicative isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \simeq_{*} \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`.

This file identifies that isomorphism with the inverse Artin map in its ordinary form:

* at every prime $`v` of $`K`, every Frobenius element above $`v` is sent to the
  class of $`v` in $`\operatorname{Cl}(K)/\operatorname{Cl}(K)^2`;
* on fractional ideals away from any finite set, the Artin automorphism of $`I` is sent to the
  class of $`I` in $`\operatorname{Cl}(K)/\operatorname{Cl}(K)^2`.

Consequently the Frobenius at $`v` is trivial exactly when the ideal class of $`v` is a square, and
the Artin automorphism of $`I` is trivial exactly when the ideal class of $`I` is a square: the
kernel of the Artin map is the principal genus. Surjectivity of the Artin map does not depend on the
signature and is
{name (full := TauCeti.Multiquadratic.artinHomAway_candidateGenusField_surjective)}`artinHomAway_candidateGenusField_surjective`.

## Main results

* {forward}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivElementaryTwoQuotient_frobenius_at_prime`:
  the imaginary genus-field isomorphism sends a Frobenius element to the ordinary class of the prime
  below it.
* {forward}`TauCeti.Multiquadratic.isArithFrobAt_candidateGenusField_eq_one_iff_of_neg`: the
  Frobenius at such a prime is trivial exactly when its ordinary ideal class is a square.
* {forward}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivElementaryTwoQuotient_artinHomAway`:
  the imaginary genus-field isomorphism sends the Artin automorphism of an ideal to its ordinary
  class.
* {forward}`TauCeti.Multiquadratic.artinHomAway_candidateGenusField_eq_one_iff_of_neg`: the Artin
  automorphism of an ideal is trivial exactly when its ordinary ideal class is a square.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §6.A.
* F. Lemmermeyer, _Reciprocity Laws: From Euler to Eisenstein_, §2.2.
-/

public section

open NumberField
open scoped IsMulCommutative NumberField nonZeroDivisors

namespace TauCeti.Multiquadratic

variable {d : ℤ}

/-- *The imaginary genus-field isomorphism sends every Frobenius to the class of the prime below
it.* Let $`d < 0` be squarefree, let {lean}`v` be a prime of $`K = \mathbb{Q}(\sqrt{d})`, and let
{lean}`Q` be a prime of the genus field above {lean}`v`. Every relative arithmetic Frobenius
{lean}`σ` at {lean}`Q` is sent by
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \simeq_{*} \operatorname{Cl}(K)/\operatorname{Cl}(K)^2` to
the ordinary ideal class of {lean}`v` modulo squares. -/
theorem autCandidateGenusFieldEquivElementaryTwoQuotient_frobenius_at_prime
    (hd : Squarefree d) (hneg : d < 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (candidateGenusFieldBase hd)))
    (Q : Ideal (𝓞 (candidateGenusField hd))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd)
    (hσ : IsArithFrobAt (𝓞 (candidateGenusFieldBase hd)) σ Q) :
    autCandidateGenusFieldEquivElementaryTwoQuotient hd hneg σ =
      Multiplicative.ofAdd
        (TauCeti.elementaryTwoQuotientMk
          (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)) := by
  simp only [autCandidateGenusFieldEquivElementaryTwoQuotient_apply]
  rw [autCandidateGenusFieldEquivNarrowElementaryTwoQuotient_frobenius_at_prime hd _ v Q σ hσ]
  simp

/-- *A prime is in the principal genus exactly when its Frobenius in the genus field is trivial.*
For negative squarefree {lean}`d` and a prime {lean}`v` of $`K = \mathbb{Q}(\sqrt{d})`, a relative
arithmetic Frobenius at any prime of the genus field above {lean}`v` is the identity exactly when
the ideal class of {lean}`v` is a square in $`\operatorname{Cl}(K)`. -/
theorem isArithFrobAt_candidateGenusField_eq_one_iff_of_neg
    (hd : Squarefree d) (hneg : d < 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (candidateGenusFieldBase hd)))
    (Q : Ideal (𝓞 (candidateGenusField hd))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd)
    (hσ : IsArithFrobAt (𝓞 (candidateGenusFieldBase hd)) σ Q) :
    σ = 1 ↔ IsSquare
      (ClassGroup.mk0 (⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩ :
        (Ideal (𝓞 (candidateGenusFieldBase hd)))⁰)) := by
  rw [← (autCandidateGenusFieldEquivElementaryTwoQuotient hd hneg).map_eq_one_iff,
    autCandidateGenusFieldEquivElementaryTwoQuotient_frobenius_at_prime hd hneg v Q σ hσ,
    ofAdd_eq_one, TauCeti.elementaryTwoQuotientMk_eq_zero_iff]

/-- *The imaginary genus-field isomorphism inverts the ideal-theoretic Artin map.* Let $`d < 0` be
squarefree, let $`K = \mathbb{Q}(\sqrt{d})`, and let {lean}`S` be any finite set of primes of
$`\mathcal{O} K`. On invertible fractional ideals of multiplicity zero along {lean}`S`, the
isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \simeq_{*} \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`
carries the Artin automorphism of {lean}`I` to the ordinary ideal class of {lean}`I` modulo squares.
-/
theorem autCandidateGenusFieldEquivElementaryTwoQuotient_artinHomAway
    (hd : Squarefree d) (hneg : d < 0)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (candidateGenusFieldBase hd))))
    (I : NumberFieldArithmetic.idealsAway (candidateGenusFieldBase hd) S) :
    autCandidateGenusFieldEquivElementaryTwoQuotient hd hneg
        (NumberFieldArithmetic.artinHomAway IsMulCommutative.is_comm.comm S
          (fun v _ Q _ _ ↦ isUnramifiedIn_candidateGenusField hd v.asIdeal Q
            inferInstance inferInstance) I) =
      Multiplicative.ofAdd
        (TauCeti.elementaryTwoQuotientMk
          (ClassGroup.mk (candidateGenusFieldBase hd)
            (I : (FractionalIdeal (𝓞 (candidateGenusFieldBase hd))⁰
              (candidateGenusFieldBase hd))ˣ))) := by
  simp only [autCandidateGenusFieldEquivElementaryTwoQuotient_apply]
  rw [autCandidateGenusFieldEquivNarrowElementaryTwoQuotient_artinHomAway hd _ S I]
  simp

/-- *The imaginary genus-field Artin map is trivial exactly on the principal genus.* For negative
squarefree {lean}`d`, let {lean}`S` be any finite set of primes of $`\mathcal{O} K`. An invertible
fractional ideal of $`K = \mathbb{Q}(\sqrt{d})` prime to {lean}`S` has trivial Artin automorphism in
$`\operatorname{Gal}(K_{\mathrm{gen}}/K)` precisely when its ideal class is a square in
$`\operatorname{Cl}(K)`. -/
theorem artinHomAway_candidateGenusField_eq_one_iff_of_neg
    (hd : Squarefree d) (hneg : d < 0)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (candidateGenusFieldBase hd))))
    (I : NumberFieldArithmetic.idealsAway (candidateGenusFieldBase hd) S) :
    NumberFieldArithmetic.artinHomAway IsMulCommutative.is_comm.comm S
        (fun v _ Q _ _ ↦ isUnramifiedIn_candidateGenusField hd v.asIdeal Q
          inferInstance inferInstance) I = 1 ↔
      IsSquare (ClassGroup.mk (candidateGenusFieldBase hd)
        (I : (FractionalIdeal (𝓞 (candidateGenusFieldBase hd))⁰
          (candidateGenusFieldBase hd))ˣ)) := by
  rw [← (autCandidateGenusFieldEquivElementaryTwoQuotient hd hneg).map_eq_one_iff,
    autCandidateGenusFieldEquivElementaryTwoQuotient_artinHomAway hd hneg S I,
    ofAdd_eq_one, TauCeti.elementaryTwoQuotientMk_eq_zero_iff]

end TauCeti.Multiquadratic
