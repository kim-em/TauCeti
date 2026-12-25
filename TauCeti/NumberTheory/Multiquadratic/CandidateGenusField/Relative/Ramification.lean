/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Quadratic
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Ramification
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import scripts.DocRoles

set_option doc.verso true

/-!
# The candidate genus field is unramified over $`\mathbb{Q}(\sqrt{d})` at the finite places

For a squarefree integer $`d`,
{forward_lean (ns := TauCeti.Multiquadratic)}`fun (hd : Squarefree d) => candidateGenusField hd` is
the compositum of the quadratic fields attached to the prime discriminants dividing
{forward_lean (ns := TauCeti.Multiquadratic)}`fundamentalDiscriminant d`, and
{forward_lean (ns := TauCeti.Multiquadratic)}`fun (hd : Squarefree d) => candidateGenusFieldBase hd`
is the copy of $`K = \mathbb{Q}(\sqrt{d})` inside it. This file proves that, for such a $`d`, every
prime of $`\mathcal{O} K` is unramified in the candidate genus field: it is an unramified extension
of $`\mathbb{Q}(\sqrt{d})` at all finite places. This is the defining property of the genus field at
the finite places, and the delicate half of the genus-field identification, since it is exactly
where ramification at $`2` and at the primes dividing $`d` has to be controlled.

The work is done by the general criterion
{name}`TauCeti.Multiquadratic.isUnramifiedIn_of_forall_ramificationIdx_eq_two`: a subfield of a
prime-discriminant compositum in which every prime belonging to a factor already has ramification
index $`2` carries all the ramification, so the compositum is unramified over it. Here that subfield
is the quadratic base, and the hypothesis is the total ramification of $`\mathbb{Q}(\sqrt{d})` at
the primes dividing its discriminant, which are exactly the primes of the prime-discriminant
factors.

For $`d < 0` the base is totally complex, hence unramified at the infinite places too
({name (scope := "TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.InfinitePlace")}`TauCeti.Multiquadratic.isUnramifiedAtInfinitePlaces_candidateGenusField`),
so the two results together give unramifiedness at _every_ place: the candidate genus field of an
imaginary quadratic field is an everywhere-unramified abelian extension of it, so it lies inside the
Hilbert class field. What remains for the genus-field identification is maximality — that it is the
largest such extension abelian over $`\mathbb{Q}` — and the isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`.

The description of the genus field as the prime-discriminant compositum is classical; see
D. A. Cox, _Primes of the Form x² + ny²_, and F. Lemmermeyer, _Reciprocity Laws_.

## Main result

* {forward}`TauCeti.Multiquadratic.isUnramifiedIn_candidateGenusField`: for squarefree $`d`, every
  prime of $`\mathcal{O} \mathbb{Q}(\sqrt{d})` is unramified in the candidate genus field.
-/

public section

open NumberField

open scoped NumberField

namespace TauCeti.Multiquadratic

variable {d : ℤ}

/-- *The candidate genus field is unramified over $`\mathbb{Q}(\sqrt{d})` at every finite place.*
For squarefree {lean}`d`, every prime of the ring of integers of the embedded base
$`\mathbb{Q}(\sqrt{d})` is unramified in the ring of integers of {lean}`candidateGenusField hd`.

This is the finite-place half of the genus-field property of {lean}`candidateGenusField hd`. -/
theorem isUnramifiedIn_candidateGenusField (hd : Squarefree d)
    (𝔭 : Ideal (𝓞 (candidateGenusFieldBase hd))) :
    Algebra.IsUnramifiedIn (𝓞 (candidateGenusField hd)) 𝔭 := by
  classical
  -- a nonprime ideal has no prime over it
  by_cases h𝔭 : 𝔭.IsPrime
  swap
  · exact fun Q hQ hl ↦ absurd (hl.over ▸ Ideal.comap_isPrime Q _) h𝔭
  obtain ⟨hs, heven, hprod⟩ := genusPrimeDiscriminants_spec hd
  refine isUnramifiedIn_of_forall_ramificationIdx_eq_two
    (fun P : {P // P ∈ genusPrimeDiscriminants hd} => P.val) (candidateGenusFieldGen hd)
    (fun P => hs P.val P.property) (fun P Q hPQ => Subtype.ext hPQ)
    (fun P Q hP hQ => heven P.val P.property Q.val Q.property hP hQ)
    (candidateGenusFieldGen_sq hd) (adjoin_range_candidateGenusFieldGen_eq_top hd) _ 𝔭 ?_
  -- Each prime belonging to a prime-discriminant factor divides `fundamentalDiscriminant d`, so
  -- the quadratic base is totally ramified there.
  intro P hlies
  have := hlies
  -- a rational square has no prime-discriminant factors, so there is nothing to check
  by_cases hnsq : IsSquare ((d : ℤ) : ℚ)
  · have hempty := (genusPrimeDiscriminants_eq_empty_iff hd).mpr
      (hd.isSquare_intCast_rat_iff_eq_one.mp hnsq)
    exact absurd P.property (by simp [hempty])
  have hdvd : ((primeDiscriminantPrime P.val : ℕ) : ℤ) ∣ fundamentalDiscriminant d :=
    (primeDiscriminantPrime_dvd P.val).trans
      (hprod ▸ Finset.dvd_prod_of_mem _ P.property)
  exact ramificationIdx_eq_two_of_dvd_fundamentalDiscriminant
    (minpoly_candidateGenusFieldBaseGen hd hnsq)
    (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd hdvd

end TauCeti.Multiquadratic
