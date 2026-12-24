/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
public import TauCeti.RingTheory.PowerSeries.Cubic.Addition
import scripts.DocRoles

set_option doc.verso true

/-!
# The group law of a CM lattice is integral in $`y`

Let $`(L, t, a_1)` be a normalised pointed lattice and $`y(z)` the Taylor series at $`0` of the
translated coordinate $`\operatorname{translatedY}(L, t, a_1)`, read in a ring $`R` through a ring
homomorphism $`\iota` from $`\mathbb{C}` to $`R`. If $`\iota a_1` lies in a subring $`\mathcal{O}`
of $`R`, then $`y(z_0 + z_1)` lies in $`\mathcal{O}[\![y(z_0), y(z_1)]\!]`
({name}`MvPowerSeries.substSubring`): the group law of the curve $`y^2 + a_1xy = x^3 + x` is a
series in the parameter $`y` with coefficients in $`\mathcal{O}`. For a CM lattice with
$`d \equiv 7 \pmod 8` squarefree, $`a_1` is integral at every prime, so this holds with
$`\mathcal{O}` the closed unit ball of any ultrametric ring with multiplicative norm, such as
$`\mathbb{C}_p`.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY`: the
  membership for a subring containing $`\iota a_1`.
* {forward}`PeriodPair.IsCMLattice.subst_add_mem_substSubring_unitClosedBall`: the membership over
  the closed unit ball, for a CM lattice.

## References

* Ported from [`New.CMLattice.translatedY_add_mem_multiSeriesRing`][LogTheta-581] in
  [src/Lib/CM/Integrality/LogTheta.lean][LogTheta] of
  https://github.com/leanprover-community/riemann-hypothesis at
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean), through
  {name}`TauCeti.subst_add_mem_substSubring_of_cubic_series` and
  {name}`PeriodPair.IsNormalizedPointed.isNormalizedCubicParametrization_taylorSeries`.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, IV.1 and IV.2.

[LogTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/CM/Integrality/LogTheta.lean
[LogTheta-581]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/CM/Integrality/LogTheta.lean#L581
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open TauCeti

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- *The group law of a normalised pointed lattice is integral in $`y`.* Let $`y(z)` be the Taylor
series at $`0` of {lean}`L.translatedY t a₁`, with coefficients mapped to a ring {lean}`R` by
{lean}`ι : ℂ →+* R`. If {lean}`ι a₁` lies in a subring {lean}`𝒪` of {lean}`R`, then $`y(z_0 + z_1)`
lies in the subring $`\mathcal{O}[\![y(z_0), y(z_1)]\!]` of series in $`y(z_0)` and $`y(z_1)` with
coefficients in {lean}`𝒪`. -/
theorem IsNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R]
    (ι : ℂ →+* R) {𝒪 : Subring R} (ha : ι a₁ ∈ 𝒪) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ∈
      MvPowerSeries.substSubring 𝒪
        (fun i : Fin 2 ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (MvPowerSeries.X i))
        (PowerSeries.hasSubst_subst_X
          (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y) :=
  -- `R` is a `ℚ`-algebra through `ι`, so it has no additive torsion
  letI : Module ℚ R := (ι.comp (algebraMap ℚ ℂ)).toModule
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  let hp := h.isNormalizedCubicParametrization_taylorSeries.map ι
  subst_add_mem_substSubring_of_cubic_series ha hp.constantCoeff_x hp.constantCoeff_y hp.equation
    hp.derivative_y

/-- *The group law of a CM lattice is integral in $`y`.* For $`d \equiv 7 \pmod 8` squarefree, a CM
lattice $`(L, t, a_1)` and a ring homomorphism {lean}`ι` from $`\mathbb{C}` into an ultrametric ring
{lean}`R` with multiplicative norm and $`\|1\| = 1` (such as $`\mathbb{C}_p`), let $`y(z)` be the
Taylor series at $`0` of {lean}`L.translatedY t a₁` with coefficients mapped by {lean}`ι`. Then
$`y(z_0 + z_1)` is a series in $`y(z_0)` and $`y(z_1)` with coefficients of norm at most $`1`. -/
theorem IsCMLattice.subst_add_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ∈
      MvPowerSeries.substSubring (Subring.unitClosedBall R)
        (fun i : Fin 2 ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (MvPowerSeries.X i))
        (PowerSeries.hasSubst_subst_X
          (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
            ι).constantCoeff_y) :=
  h.isNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι))

end PeriodPair
