/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
public import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.FixedField
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification indices and the fundamental identity in the double coset law

Let $`M / K` be a finite Galois extension of number fields with group $`G`, let $`H` be a subgroup
of $`G` with fixed field $`E = M^H`, and let $`Q` be a prime of $`\mathcal{O} M` above a prime $`p`
of $`\mathcal{O} K`, with decomposition group $`D` and inertia group $`I`. The double coset law
({name}`Ideal.doubleCosetQuotientEquivPrimesOverOfIsInvariant`) indexes the primes of
$`\mathcal{O} E` above $`p` by $`H \backslash G / D`, the class of $`\sigma` corresponding to
$`\mathfrak{q}_{\sigma} = \sigma Q \cap \mathcal{O} E`. This file reads the ramification index of
$`\mathfrak{q}_{\sigma}` over $`p` off the conjugate inertia group and expresses the fundamental
identity $`\Sigma e(\mathfrak{q}_{\sigma} / p) f(\mathfrak{q}_{\sigma} / p) = [E : K]` in these
double-coset coordinates:

$`e(\mathfrak{q}_{\sigma} / p) = [\sigma I \sigma^{-1} : H \cap \sigma I \sigma^{-1}]`.

The conjugate $`\sigma I \sigma^{-1}` is written {name}`MulAut.conj` σ • I acting by $`\sigma` on
$`I`. The residue degree is not obtained by the same recipe with $`D/I` in place of $`D`: the image
of $`H \cap \sigma D \sigma^{-1}` in $`D/I` need not be the intersection of the image of $`H` with
$`\sigma(D/I)\sigma^{-1}`.

The local degrees $`e(\mathfrak{q}_{\sigma} / p) f(\mathfrak{q}_{\sigma} / p) = |H\sigma D| / |H|`
are read off the double coset by the invariant-ring results in
{module}`TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic`, which apply directly
to the canonical invariant-ring equivalence for these rings of integers. Summed over
$`H \backslash G / D` they give the field degree $`[E : K]`.

## Main results

* {forward}`Ideal.ramificationIdx_under_fixedField_smul_eq_relIndex`:
  $`e(\mathfrak{q}_{\sigma}) = [\sigma I \sigma^{-1} : H \cap \sigma I \sigma^{-1}]`.
* {forward}`Ideal.sum_ramificationIdx_mul_inertiaDeg_doubleCoset_eq_finrank`: the fundamental
  identity $`\sum_{H \backslash G / D} e(\mathfrak{q}_{\sigma}) f(\mathfrak{q}_{\sigma}) = [E : K]`
  in double-coset coordinates.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9, page 55, where the
  double coset law is recorded and its proof left to the reader.
* G. J. Janusz, _Algebraic Number Fields_, Chapter I.
-/

public section

open IntermediateField MulAction NumberField

open scoped NumberField Pointwise

namespace Ideal

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

/-- *The ramification index of $`\sigma Q \cap \mathcal{O} (M^H)` is an index of inertia groups*:
$`e = [\sigma I \sigma^{-1} : H \cap \sigma I \sigma^{-1}]`, where $`I` is the inertia group of
{lean}`Q`. -/
theorem ramificationIdx_under_fixedField_smul_eq_relIndex (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (H : Subgroup (M ≃ₐ[K] M)) (σ : M ≃ₐ[K] M) :
    ((σ • Q).under (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) =
      H.relIndex (MulAut.conj σ • Q.inertia (M ≃ₐ[K] M)) := by
  rw [ramificationIdx_under_fixedField_eq_relIndex, inertia_smul, TauCeti.map_conj_eq_conj_smul]

/-- *The fundamental identity in double-coset coordinates.* The primes of the fixed field $`M^H`
above {lean}`p` are indexed by $`H \backslash \operatorname{Gal}(M/K) / D(Q)`; their ramification
indices times their residue degrees sum to the degree of $`M^H` over {lean}`K`. -/
theorem sum_ramificationIdx_mul_inertiaDeg_doubleCoset_eq_finrank
    (p : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver p]
    (H : Subgroup (M ≃ₐ[K] M)) :
    (∑ᶠ q : DoubleCoset.Quotient (H : Set (M ≃ₐ[K] M))
        (stabilizer (M ≃ₐ[K] M) Q : Set (M ≃ₐ[K] M)),
      (Q.doubleCosetQuotientEquivPrimesOverOfIsInvariant p H (𝓞 ↥(fixedField H)) q :
        Ideal (𝓞 ↥(fixedField H))).ramificationIdx (𝓞 K) *
        (Q.doubleCosetQuotientEquivPrimesOverOfIsInvariant p H (𝓞 ↥(fixedField H)) q :
          Ideal (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K)) = Module.finrank K ↥(fixedField H) := by
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 ↥(fixedField H)) ↥(fixedField H)]
  exact sum_ramificationIdx_mul_inertiaDeg_doubleCosetOfIsInvariant_eq_finrank p Q H _

end Ideal
