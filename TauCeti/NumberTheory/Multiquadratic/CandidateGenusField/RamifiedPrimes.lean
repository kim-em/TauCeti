/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import scripts.DocRoles

set_option doc.verso true

/-!
# The candidate genus field has degree $`2^t`

For a squarefree integer $`d`, the degree of
{forward_lean (ns := TauCeti.Multiquadratic)}`candidateGenusField` (for the squarefreeness
hypothesis hd) over $`\mathbb{Q}` was computed in
{module}`TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Degree` as
$`2^{\#\operatorname{genusPrimeDiscriminants}(hd)}`, and its degree over the embedded copy of
$`\mathbb{Q}(\sqrt{d})` in
{module}`TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree` as $`2^{t - 1}`
for the same $`t`. Those exponents count a _chosen_ prime-discriminant factorization of
{forward_lean (ns := TauCeti.Multiquadratic)}`fundamentalDiscriminant d`. This file replaces them by
the intrinsic invariant of $`K = \mathbb{Q}(\sqrt{d})` that genus theory names: the number $`t` of
rational primes ramifying in $`K`.

That identification is {name}`TauCeti.Multiquadratic.ncard_ramifiedPrimes_eq_card`, so all that
happens here is the substitution. Its point is that the exponents no longer depend on the choice
made by {forward_lean (ns := TauCeti.Multiquadratic)}`genusPrimeDiscriminants`, and that the
relative degree now reads as the classical $`2^{t - 1}` — the field-theoretic half of the
genus-theory $`2`-rank formula, whose remaining half is the isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2` with
the _narrow_ class group. For $`d` not a rational square, that isomorphism is
{name (scope := "TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GenusCharacter")}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivNarrowElementaryTwoQuotient`
in
{module -checked}`TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GenusCharacter`.
The narrow class group is the right object here because
{forward_lean (ns := TauCeti.Multiquadratic)}`candidateGenusField` is unramified only at the finite
places; for imaginary $`d` it agrees with $`\operatorname{Cl}(K)`, while for real $`d` the ordinary
quotient can be smaller.

The $`2^{t - 1}` count for the genus field is classical; see D. A. Cox, *Primes of the Form
x² + ny²*, and F. Lemmermeyer, _Reciprocity Laws_.

## Main results

In the namespace TauCeti.Multiquadratic:

* {forward (full := TauCeti.Multiquadratic.finrank_candidateGenusField_eq_two_pow_ncard_ramifiedPrimes)}`finrank_candidateGenusField_eq_two_pow_ncard_ramifiedPrimes`.
* {forward (full := TauCeti.Multiquadratic.finrank_candidateGenusField_over_candidateGenusFieldBase_eq_two_pow_ncard_ramifiedPrimes)}`finrank_candidateGenusField_over_candidateGenusFieldBase_eq_two_pow_ncard_ramifiedPrimes`.
-/

public section

open Polynomial
open scoped NumberField
open NumberField (ramifiedPrimes)

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- *The chosen prime-discriminant factorization has as many members as $`\mathbb{Q}(\sqrt{d})` has
ramified primes.* -/
theorem card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd : Squarefree d) :
    (genusPrimeDiscriminants hd).card = (ramifiedPrimes K).ncard := by
  obtain ⟨hs, -, hprod⟩ := genusPrimeDiscriminants_spec hd
  exact (ncard_ramifiedPrimes_eq_card hmin hgen hd hs hprod).symm

/-- *The candidate genus field of $`\mathbb{Q}(\sqrt{d})` has degree $`2^t` over $`\mathbb{Q}`*,
where $`t` is the number of rational primes ramifying in $`\mathbb{Q}(\sqrt{d})`. -/
theorem finrank_candidateGenusField_eq_two_pow_ncard_ramifiedPrimes
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd : Squarefree d) :
    Module.finrank ℚ (candidateGenusField hd) = 2 ^ (ramifiedPrimes K).ncard := by
  rw [finrank_candidateGenusField hd,
    card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes hmin hgen hd]

/-- *The candidate genus field of $`\mathbb{Q}(\sqrt{d})` has degree $`2^{t - 1}` over
$`\mathbb{Q}(\sqrt{d})`*, where $`t` is the number of rational primes ramifying in
$`\mathbb{Q}(\sqrt{d})`. This is the field-theoretic side of the genus-theory $`2`-rank formula. The
class-group side, that the elementary-$`2` quotient of the _narrow_ class group
$`\operatorname{Cl}^+(K)` has rank $`t - 1`, is
{name (scope := "TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank")}`TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one`
in {module -checked}`TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank`. For {lean}`d` not a
rational square the two sides are matched by the isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2`,
which is
{name (scope := "TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GenusCharacter")}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivNarrowElementaryTwoQuotient`
in
{module -checked}`TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GenusCharacter`.
-/
theorem finrank_candidateGenusField_over_candidateGenusFieldBase_eq_two_pow_ncard_ramifiedPrimes
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd : Squarefree d) :
    Module.finrank (candidateGenusFieldBase hd) (candidateGenusField hd) =
      2 ^ ((ramifiedPrimes K).ncard - 1) := by
  rw [finrank_candidateGenusField_over_candidateGenusFieldBase hd,
    card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes hmin hgen hd]

end TauCeti.Multiquadratic
