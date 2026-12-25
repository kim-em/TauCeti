/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.Algebra.Group.Hom.SplittingTwist

set_option doc.verso true

/-!
# Rank twists of base changes from $`U(1)`

Let $`E` be a CM field and $`\upsilon` a Hecke character of $`E` inverted by complex conjugation,
such as a splitting character
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_conj`). For an automorphic
character $`\nu` of the norm-one torus $`U(1)` and $`k : \mathbb{N}`, the _rank-$`k` twist_ of
$`\nu` is the Hecke character
$`\nu_k = \nu(\cdot / \operatorname{conj}(\cdot)) \cdot \upsilon^{-k}`, written
$`\operatorname{ofNormOneHom}(\nu) \cdot {\upsilon^{-1}}^k`. By
{name (scope := "TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Rank")}`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.isSplittingOfRank_iff`,
these are exactly the characters splitting of rank $`k`.

Write $`\upsilon_1` for the restriction of $`\upsilon` to the norm-one ideles, an automorphic
character of $`U(1)`
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicRestriction`), whose base change
is $`\upsilon^2`
({name}`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_normOneAutomorphicRestriction`). The
rank twists satisfy the identities

* $`(\nu\nu')_{k+l} = \nu_k \nu'_l`;
* $`(\nu^{-1} \upsilon_1^k)_k = (\nu_k)^{-1}`;
* $`(\nu \upsilon_1^l)_{k+2l} = \nu_k`;
* $`(\upsilon_1^m)_{n+m} = \upsilon^{m-n}`, the case of $`n` signs $`+1` and $`m` signs $`-1`;
* $`(\nu \upsilon_1^{\lfloor n/2\rfloor})_n` is the base change of $`\nu` for $`n` even and the base
  change times $`\upsilon^{-1}` for $`n` odd.

They are instances of the group identities of {module}`TauCeti.Algebra.Group.Hom.SplittingTwist`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean][SplittingCharacters]:
New.AutChar.spaceChar\_mul, New.AutChar.spaceChar\_inv\_mul\_upsilonU1\_pow,
New.AutChar.spaceChar\_add\_two\_mul, New.AutChar.spaceChar\_stdChar,
New.AutChar.spaceChar\_rankTwist\_eq\_ite and New.AutChar.inv\_spaceChar\_rankTwist\_inv.

## References

* M. Harris, S. S. Kudla and W. J. Sweet, _Theta dichotomy for unitary groups_, J. Amer. Math. Soc.
  9 (1996), §1.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SplittingCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- Rank twists are multiplicative: $`(\nu\nu')_{k+l} = \nu_k \nu'_l`. -/
theorem ofNormOneHom_mul_mul_inv_pow_add (υ : HeckeCharacter E)
    (ν ν' : normOneAutomorphicCharacters E) (k l : ℕ) :
    ofNormOneHom (ν * ν') * υ⁻¹ ^ (k + l) =
      (ofNormOneHom ν * υ⁻¹ ^ k) * (ofNormOneHom ν' * υ⁻¹ ^ l) :=
  MonoidHom.map_mul_mul_inv_pow_add _ υ ν ν' k l

section Conj

variable {υ : HeckeCharacter E} (hυ : ∀ c, υ (complexConj E • c) = (υ c)⁻¹)
include hυ

/-- Inverse of a rank twist: $`(\nu^{-1} \upsilon_1^k)_k = (\nu_k)^{-1}`. -/
theorem ofNormOneHom_inv_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_eq_inv
    (ν : normOneAutomorphicCharacters E) (k : ℕ) :
    ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction υ ^ k) * υ⁻¹ ^ k =
      (ofNormOneHom ν * υ⁻¹ ^ k)⁻¹ :=
  MonoidHom.map_inv_mul_pow_mul_inv_pow_eq_inv _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν k

/-- Shifting the rank by $`2l` against $`\upsilon_1^l`: $`(\nu \upsilon_1^l)_{k+2l} = \nu_k`. -/
theorem ofNormOneHom_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_add_two_mul
    (ν : normOneAutomorphicCharacters E) (k l : ℕ) :
    ofNormOneHom (ν * normOneAutomorphicRestriction υ ^ l) * υ⁻¹ ^ (k + 2 * l) =
      ofNormOneHom ν * υ⁻¹ ^ k :=
  MonoidHom.map_mul_pow_mul_inv_pow_add_two_mul _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν k l

/-- The standard character of {lean}`n` signs $`+1` and {lean}`m` signs $`-1`:
$`(\upsilon_1^m)_{n+m} = \upsilon^{m-n}`. -/
theorem ofNormOneHom_normOneAutomorphicRestriction_pow_mul_inv_pow_add (n m : ℕ) :
    ofNormOneHom (normOneAutomorphicRestriction υ ^ m) * υ⁻¹ ^ (n + m) =
      υ ^ ((m : ℤ) - n) :=
  MonoidHom.map_pow_mul_inv_pow_add _ (ofNormOneHom_normOneAutomorphicRestriction hυ) n m

/-- Reduction of a rank twist to its parity: $`(\nu \upsilon_1^{\lfloor n/2\rfloor})_n` is the base
change of {lean}`ν` for {lean}`n` even and the base change times $`\upsilon^{-1}` for {lean}`n` odd.
-/
theorem ofNormOneHom_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    (ν : normOneAutomorphicCharacters E) (n : ℕ) :
    ofNormOneHom (ν * normOneAutomorphicRestriction υ ^ (n / 2)) * υ⁻¹ ^ n =
      if Even n then ofNormOneHom ν else ofNormOneHom ν * υ⁻¹ :=
  MonoidHom.map_mul_pow_div_two_mul_inv_pow_eq_ite _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν n

/-- The inverse of the parity reduction of $`\nu^{-1}`:
$`((\nu^{-1} \upsilon_1^{\lfloor n/2\rfloor})_n)^{-1}` is the base change of {lean}`ν` for {lean}`n`
even and the base change times {lean}`υ` for {lean}`n` odd. -/
theorem inv_ofNormOneHom_inv_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    (ν : normOneAutomorphicCharacters E) (n : ℕ) :
    (ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction υ ^ (n / 2)) * υ⁻¹ ^ n)⁻¹ =
      if Even n then ofNormOneHom ν else ofNormOneHom ν * υ :=
  MonoidHom.inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν n

end Conj

end TauCeti.GlobalNumberFields.HeckeCharacter
