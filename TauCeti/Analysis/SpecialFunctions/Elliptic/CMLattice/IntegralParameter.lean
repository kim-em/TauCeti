/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate $`x` of a CM lattice is an integral series in $`y`

Let $`C` be a CM lattice with $`d \equiv 7 \pmod 8` squarefree, and read the Taylor series at $`0`
of its translated coordinates $`x(z)` and $`y(z)` in a ring $`R` through a ring homomorphism
$`\iota` from $`\mathbb{C}` to $`R`, where $`R` is an ultrametric ring with multiplicative norm such
as $`\mathbb{C}_p`. The coefficient $`a_1` is integral at every prime
({name}`PeriodPair.IsCMLattice.norm_map_le_one`), so with $`\mathcal{O}` the closed unit ball of
$`R`, $`x(z)` lies in the ring $`\mathcal{O}[\![y]\!]` of series in $`y(z)` with coefficients in
$`\mathcal{O}` ({name}`PowerSeries.substSubring`), and $`d/dz` maps $`\mathcal{O}[\![y]\!]` into
itself. These are the CM instances of
{name}`PeriodPair.IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring` and
{name}`PeriodPair.IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY`.

## Main results

* {forward}`PeriodPair.IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall`: $`x`
  is a series in $`y` with coefficients of norm at most $`1`.
* {forward}`PeriodPair.IsCMLattice.derivative_mem_substSubring_unitClosedBall`: so is the derivative
  of every such series.

## References

* The statements follow the source's lemma that the Taylor series of the translated $`x` lies in its
  integral series ring and the source's lemma that the derivative maps its integral series ring into
  itself in [grh/src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] of
  https://github.com/lsernau/grh-lean at [72fead1][grhlean-72fead1] (Apache 2.0).

[IntegralParameter]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open TauCeti

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- *The coordinate $`x` of a CM lattice is an integral series in $`y`.* Let $`C` be a CM lattice
with $`d \equiv 7 \pmod 8` squarefree, and {lean}`ι : ℂ →+* R` a ring map to an ultrametric ring
with multiplicative norm. Then the Taylor series at $`0` of {lean}`L.translatedX t`, with
coefficients mapped by {lean}`ι`, is a series in the mapped Taylor series of
{lean}`L.translatedY t a₁` with coefficients of norm at most $`1`. -/
theorem IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) :
    (taylorSeries (L.translatedX t) 0).map ι ∈
      PowerSeries.substSubring (Subring.unitClosedBall R)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y :=
  h.isNormalizedPointed.taylorSeries_translatedX_mem_substSubring ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι))

/-- *$`d/dz` preserves the integral series in $`y` of a CM lattice.* In the setting of
{name}`IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall`, the derivative of a
series in the mapped Taylor series of {lean}`L.translatedY t a₁` with coefficients of norm at most
$`1` is again such a series. -/
theorem IsCMLattice.derivative_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) {f : PowerSeries R}
    (hf : f ∈ PowerSeries.substSubring (Subring.unitClosedBall R)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
        ι).constantCoeff_y) :
    PowerSeries.derivative f ∈ PowerSeries.substSubring (Subring.unitClosedBall R)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
        ι).constantCoeff_y :=
  h.isNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)) hf

end PeriodPair
