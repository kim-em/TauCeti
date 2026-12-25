/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.CharacterMap
public import TauCeti.GroupTheory.SpecificGroups.CFSG.HalfFrobenius

set_option doc.verso true

/-!
# Character maps of half-Frobenius maps on simply connected points

For a Suzuki--Ree index $`d`, the exceptional isogeny $`\tau` of the simply connected Chevalley
group of the underlying Dynkin type is pinned by its values on the positive and negative simple root
subgroups,

```
τ (x_{±αᵢ}(u)) = x_{±α_{σ i}}(cᵢ^{±1} u ^ eᵢ),
```

where $`\sigma` is the length permutation {name}`TauCeti.SuzukiReeIndex.lengthPerm`, the exponent
$`e_i` = {name}`TauCeti.SuzukiReeIndex.exponent` $`i` is $`1` at a long node and the defining
characteristic at a short one, and the units $`c_i` are signs. This file proves that every
endomorphism of the points of $`G_{sc}(t)` with these simple-root values pulls characters of the
whole torus back by the weight map of the independently defined root-datum isogeny
{name}`TauCeti.SuzukiReeIndex.datumSpecialIsogeny`, and that its $`2m + 1`-st power, the Steinberg
map of the index, pulls them back by the weight map of
{name}`TauCeti.SuzukiReeIndex.datumSteinberg`.

The value ring is any commutative ring of the defining exponential characteristic, in particular the
algebraic closure
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Closure")}`TauCeti.ValidLieTypeIndex.Closure`
of the index. The construction of $`\tau` itself is not addressed here: these statements reduce its
character compatibility to its pinned simple-root equations, through the generic computation
{name}`TauCeti.DynkinType.isCharacterMap_scChevalleyDatum_of_rootSubgroupPoints` and the coordinate
form {name}`TauCeti.SuzukiReeIndex.datumSpecialIsogeny_weightMap_apply` of the root-datum isogeny.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 10, Theorem 28.
* R. W. Carter, _Simple Groups of Lie Type_, §§12.3–12.4.
* A.-C. Radu, _On the cohomology of the Ree groups and kernels of exceptional isogenies_,
  arXiv:2108.06291v2, §2.2, for the odd-power construction.
-/

public section

namespace TauCeti.SuzukiReeIndex

open DynkinType

universe v

variable (d : SuzukiReeIndex) {A : Type v} [CommRing A] [ExpChar A d.val.characteristic]

/-- *Character compatibility of the exceptional isogeny.* An endomorphism of the points of the
simply connected Chevalley group of a Suzuki--Ree index which sends $`x_{\pm\alpha_i}(u)` to
$`x_{\pm\alpha_{\sigma i}}(c_i^{\pm 1} u^{e_i})`, for the length permutation $`\sigma` and the
exponents $`e_i` of the index, pulls characters of the torus back by the weight map of the
root-datum special isogeny. -/
theorem isCharacterMap_datumSpecialIsogeny_of_rootSubgroupPoints
    (τ : (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points A →*
      (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points A)
    (c : Fin d.val.rank → Aˣ)
    (hpos : ∀ i (u : A),
      τ ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) A (Multiplicative.ofAdd u)) =
        (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i)) A
          (Multiplicative.ofAdd (c i * u ^ d.exponent i)))
    (hneg : ∀ i (u : A),
      τ ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) A (Multiplicative.ofAdd u)) =
        (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))) A
          (Multiplicative.ofAdd (((c i)⁻¹ : Aˣ) * u ^ d.exponent i))) :
    IsCharacterMap ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).torusPoints A) τ
      d.datumSpecialIsogeny.weightMap :=
  isCharacterMap_scChevalleyDatum_of_rootSubgroupPoints τ d.lengthPerm c d.exponent
    d.neg_one_pow_exponent hpos hneg _ d.datumSpecialIsogeny_weightMap_apply

/-- *Character compatibility of the Suzuki--Ree Steinberg map.* For an endomorphism with the
pinned simple-root values of the exceptional isogeny, its power with the index's odd field
exponent $`2m + 1` pulls characters of the torus back by the weight map of the root-datum
Steinberg map of the index. -/
theorem isCharacterMap_datumSteinberg_of_rootSubgroupPoints
    (τ : Monoid.End ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).points A))
    (c : Fin d.val.rank → Aˣ)
    (hpos : ∀ i (u : A),
      τ ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) A (Multiplicative.ofAdd u)) =
        (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i)) A
          (Multiplicative.ofAdd (c i * u ^ d.exponent i)))
    (hneg : ∀ i (u : A),
      τ ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) A (Multiplicative.ofAdd u)) =
        (d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).rootSubgroupPoints
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid (d.lengthPerm i))) A
          (Multiplicative.ofAdd (((c i)⁻¹ : Aˣ) * u ^ d.exponent i))) :
    IsCharacterMap ((d.val.dynkinType.scChevalleyDatum d.val.dynkinType_valid).torusPoints A)
      (τ ^ d.val.fieldExponent) d.datumSteinberg.weightMap := by
  rw [datumSteinberg_weightMap_eq_pow]
  exact (d.isCharacterMap_datumSpecialIsogeny_of_rootSubgroupPoints τ c hpos hneg).pow
    d.val.fieldExponent

end TauCeti.SuzukiReeIndex
