/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Weight
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Character orthogonality for the ideal weight of a Galois character

For a finite *abelian* Galois extension $`L / K` of number fields, summing $`(\chi \sigma)^{-1}`
against the ideal weight {name}`MonoidHom.galoisCharacterWeight` of $`\chi` over all characters
$`\chi`, monoid homomorphisms from $`\operatorname{Gal}(L/K)` to $`\mathbb{C}^\times` selects one
Frobenius fibre: at a height-one prime $`\mathfrak{p}` unramified in $`L` the sum is
$`\#\operatorname{Gal}(L/K)` when the Frobenius at $`\mathfrak{p}` is $`\sigma`, and $`0` otherwise.
At a ramified prime it is $`0`, because every summand is.

What the identity buys is a change of index: an indicator of the single condition
$`\operatorname{Frob}(\mathfrak{p}) = \sigma` becomes a sum over the character group, in which each
character contributes an ideal weight that is completely multiplicative, and so is open to
Euler-product and Dirichlet-series methods.

## Main results

* {forward}`AlgEquiv.sum_inv_mul_galoisCharacterWeight_apply_of_unramified`: the orthogonality
  identity at an unramified height-one prime, selecting the fibre of a chosen $`\sigma`.
* {forward}`AlgEquiv.sum_inv_mul_galoisCharacterWeight_pow_apply_of_unramified`: the same identity
  for the $`j`-th power of the weight, selecting the primes whose Frobenius has $`j`-th power
  $`\sigma`.
* {forward}`AlgEquiv.sum_inv_mul_galoisCharacterWeight_apply_eq_zero_of_mem_ramifiedPrimes`: the sum
  vanishes at a ramified prime, for the trivial reason that every summand does.

## Implementation notes

The inverse sits on the tag $`\sigma`, never on the Frobenius argument. Without it the sum is
$`\sum_{\chi} \chi(\sigma \operatorname{Frob}(\mathfrak{p}))`, the indicator of
$`\operatorname{Frob}(\mathfrak{p}) = \sigma^{-1}`, which is a different fibre whenever $`\sigma` is
not an involution.

Commutativity enters as an {name}`IsMulCommutative` instance argument on the group of $`K`-algebra
automorphisms of $`L`, a {lean}`Prop`-class, rather than as a {name}`CommGroup` instance argument:
the group of $`K`-algebra automorphisms of $`L` already carries a {name}`Group` instance, and a
second bundled group structure on the same type would be a diamond. Mathlib supplies the bundled
form from the mixin as a scoped instance in the {name}`IsMulCommutative` namespace, deliberately
kept out of global synthesis, so the proofs open that scope. The abelian hypothesis is what
{name}`CommGroup.sum_inv_mul_monoidHom_apply_eq_ite` requires; $`\operatorname{Gal}(K(\zeta_m)/K)`
satisfies it by
{name (scope := "Mathlib.NumberTheory.Cyclotomic.Gal")}`IsCyclotomicExtension.Aut.commGroup`.

The sum ranges over the full character group, whose cardinality equals the {name}`Nat.card` of
the group of $`K`-algebra automorphisms of $`L` by Mathlib's duality for finite abelian groups;
that equality is what puts the {name}`Nat.card` of that automorphism group on the right rather than
the cardinality of the dual.

## References

The orthogonality relation and its use to select a Frobenius fibre are adapted from the source's
character-sum lemma for Galois characters and the pair of cyclotomic orthogonality lemmas for the
matching case / the non-matching case in [CebotarevDensity/Cyclotomic.lean][Cyclotomic] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [55a89985d47a3befcf6069aca1da250ff088b5c7][chebotarevdensity-55a8998],
which attributes the argument to Sharifi, _Algebraic Number Theory_, 7.2.1 step (iii), p. 142. The
statements here are in {tactic}`if`-normal form rather than split into matching and non-matching
cases, are taken at the level of the ideal weight rather than of
$`\chi(\operatorname{Frob}(\mathfrak{p}))` directly, and hold for a general abelian extension rather
than a cyclotomic one.

[Cyclotomic]: https://github.com/CBirkbeck/chebotarev-density/blob/55a89985d47a3befcf6069aca1da250ff088b5c7/CebotarevDensity/Cyclotomic.lean
[chebotarevdensity-55a8998]: https://github.com/CBirkbeck/chebotarev-density/tree/55a89985d47a3befcf6069aca1da250ff088b5c7
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

open NumberField NumberField.Chebotarev

namespace AlgEquiv

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- *Orthogonality at a ramified prime.* Every character's weight vanishes there, so any
character sum against it does too. No commutativity is needed. -/
theorem sum_inv_mul_galoisCharacterWeight_apply_eq_zero_of_mem_ramifiedPrimes (σ : L ≃ₐ[K] L)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : 𝔭 ∈ ramifiedPrimes K L) :
    ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal = 0 :=
  Finset.sum_eq_zero fun χ _ ↦ by
    rw [(MonoidHom.galoisCharacterWeight_apply_eq_zero_iff χ 𝔭).mpr h𝔭, mul_zero]

open scoped Classical IsMulCommutative in
/-- *Character orthogonality for a power of the Galois character weight.* For $`L / K` abelian,
{lean}`σ` a chosen element of $`\operatorname{Gal}(L/K)`, {lean}`𝔭` a height-one prime unramified in
{lean}`L` and {lean}`j` a natural number, summing $`(\chi \sigma)^{-1}` against the {lean}`j`-th
power of the weight at {lean}`𝔭` gives $`\#\operatorname{Gal}(L/K)` when the {lean}`j`-th power of
the Frobenius at {lean}`𝔭` is {lean}`σ`, and $`0` otherwise.

This is the form the prime-power terms of a logarithmic derivative need: the weight at
$`\mathfrak{p}^j` is
$`\chi(\operatorname{Frob}(\mathfrak{p}))^j = \chi(\operatorname{Frob}(\mathfrak{p})^j)`, so the
power lands on the Frobenius argument and the inverse stays on the tag. -/
theorem sum_inv_mul_galoisCharacterWeight_pow_apply_of_unramified
    [IsMulCommutative (L ≃ₐ[K] L)] (σ : L ≃ₐ[K] L) (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (j : ℕ) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal ^ j =
      if (artinSymbol (L := L) 𝔭.asIdeal hur).out ^ j = σ then (Nat.card (L ≃ₐ[K] L) : ℂ)
      else 0 := by
  have hexp : Monoid.exponent (L ≃ₐ[K] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent (L ≃ₐ[K] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  calc ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal ^ j
      = ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ ((artinSymbol (L := L) 𝔭.asIdeal hur).out ^ j) : ℂˣ) : ℂ) :=
        Finset.sum_congr rfl fun χ _ ↦ by
          rw [MonoidHom.galoisCharacterWeight_apply_of_unramified χ 𝔭 hur, map_pow,
            Units.val_pow_eq_pow_val]
    _ = _ := CommGroup.sum_inv_mul_monoidHom_apply_eq_ite _ _

open scoped Classical in
/-- *Character orthogonality for the Galois character weight.* For $`L / K` abelian, {lean}`σ` a
chosen element of $`\operatorname{Gal}(L/K)` and {lean}`𝔭` a height-one prime unramified in
{lean}`L`, summing $`(\chi \sigma)^{-1}` against the weight over every character gives
$`\#\operatorname{Gal}(L/K)` when the Frobenius at {lean}`𝔭` is {lean}`σ`, and $`0` otherwise. This
is the identity that selects one Frobenius fibre.

The inverse sits on the tag {lean}`σ`, never on the Frobenius argument: dropping it would leave
$`\sum_{\chi} \chi(\sigma \operatorname{Frob}(\mathfrak{p}))`, the indicator of
$`\operatorname{Frob}(\mathfrak{p}) = \sigma^{-1}`, which is a different fibre whenever {lean}`σ` is
not an involution.

{name}`artinSymbol` returns a conjugacy class and {name}`Quotient.out` picks a representative, but
the value does not depend on that choice for any group: a character lands in $`\mathbb{C}^x`, which
is abelian, so it kills commutators and is constant on conjugacy classes. What commutativity is
needed for is the count on the right — over a nonabelian group the character sum detects the image
of the class in the abelianization, not the condition $`\operatorname{Frob}(\mathfrak{p}) = \sigma`.
-/
theorem sum_inv_mul_galoisCharacterWeight_apply_of_unramified [IsMulCommutative (L ≃ₐ[K] L)]
    (σ : L ≃ₐ[K] L) (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal =
      if (artinSymbol (L := L) 𝔭.asIdeal hur).out = σ then (Nat.card (L ≃ₐ[K] L) : ℂ) else 0 := by
  simpa only [pow_one] using sum_inv_mul_galoisCharacterWeight_pow_apply_of_unramified σ 𝔭 hur 1

end AlgEquiv
