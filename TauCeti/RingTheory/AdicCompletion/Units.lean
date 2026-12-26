/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic completion of the units of an integrally closed subring

Let $`R` be integrally closed in a commutative ring $`A`, for instance the ring of integers
$`\mathcal{O} F` of a number field $`F` inside $`F`. Regard the unit groups as abelian groups,
$`\operatorname{Additive}(R^x)` and $`\operatorname{Additive}(A^x)`, and complete them at an ideal
$`I` of $`\mathbb{Z}`; for $`I = (p)` this is the $`p`-adic completion $`\lim A^x / (A^x)^{p^m}` of
the multiplicative group. The completion of $`R^x` injects into that of $`A^x`
({forward}`IsIntegrallyClosedIn.adicCompletion_map_units_injective`).

The reason is that $`R^x` is saturated in $`A^x`: an element of $`A^x` with a nonzero power in
$`R^x` is integral over $`R`, so it lies in $`R`, and it is a unit of $`R` because a power of it is
({name}`IsIntegrallyClosedIn.exists_units_map_eq_of_zpow_eq`). Integral closedness is needed:
$`\mathbb{Z}^x = \{\pm 1\}` has $`2`-adic completion $`\mathbb{Z}/2`, while $`-1` is a $`2^m`-th
power in $`\mathbb{C}^x` for every $`m`, so the map from the completion of $`\mathbb{Z}^x` to that
of $`\mathbb{C}^x` is zero. Hence $`R^x \cap (A^x)^{p^m} = (R^x)^{p^m}` for every $`m`, and
{name}`AdicCompletion.map_injective_of_smul_mem_range` applies. No finite generation is needed;
$`F^x` is not finitely generated, so Mathlib's {name}`AdicCompletion.map_injective` for finite
modules over a Noetherian ring does not apply. When $`R^x` is finitely generated, as for
$`\mathcal{O} F` by Dirichlet's unit theorem, its $`p`-adic completion is
$`\mathbb{Z}_p \otimes R^x`
({name (scope := "TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion")}`PadicInt.tensorAdicCompletionEquiv`).

## Main results

* {forward}`IsIntegrallyClosedIn.adicCompletion_map_units_injective`: completion at any ideal of
  $`\mathbb{Z}` carries the inclusion $`R^x \to A^x` to an injective map.

## References

* K. Rubin, _Euler Systems_ (1999 draft), Chapter I, §6.2, Definition 6.2 (the completion of
  the global units).
-/

public section

namespace IsIntegrallyClosedIn

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

/-- *The completion of the units of an integrally closed subring injects.* If {lean}`R` is
integrally closed in {lean}`A`, then for every ideal {lean}`I` of $`\mathbb{Z}` the inclusion
$`R^x \to A^x`, regarded as a map of abelian groups, stays injective after {lean}`I`-adic
completion. For the ring of integers of a number field $`F` and $`I = (p)`, this embeds the
$`p`-adic completion of the global units in that of $`F^x`. -/
theorem adicCompletion_map_units_injective (I : Ideal ℤ) :
    Function.Injective (AdicCompletion.map I
      (MonoidHom.toAdditive (Units.map (algebraMap R A : R →* A))).toIntLinearMap) := by
  refine AdicCompletion.map_injective_of_smul_mem_range I
    (fun x y h ↦ Additive.toMul.injective <|
      Units.map_injective (IsIntegralClosure.algebraMap_injective R R A)
        (by simpa using congr(($h).toMul)))
    fun a ha y ⟨x, hx⟩ ↦ ?_
  -- `a • y = x` reads `y ^ a = x` in `Aˣ`, so `y` comes from `Rˣ` by saturation.
  obtain ⟨v, hv⟩ := exists_units_map_eq_of_zpow_eq ha (y := y.toMul) (w := x.toMul)
    (by simpa using congr(($hx).toMul).symm)
  exact ⟨Additive.ofMul v, by simp [hv]⟩

end IsIntegrallyClosedIn
