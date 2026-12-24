/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.BaseChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IntegralParameter
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal group law of a CM lattice over the integers

Let $`C = (\Lambda, t, a_1)` be a CM lattice with $`d \equiv 7 \pmod 8` squarefree, and read the
Taylor series at $`0` of its translated coordinates $`x(z)`, $`y(z)` in a $`\mathbb{Q}`-algebra $`R`
through $`\iota`, a ring homomorphism from $`\mathbb{C}` to $`R`, where $`R` is an ultrametric ring
with multiplicative norm such as $`\mathbb{C}_p`. Let $`\mathcal{O}` be the closed unit ball of
$`R`. As $`\|\iota a_1\| \le 1` ({name}`PeriodPair.IsCMLattice.norm_map_le_one`), $`\iota a_1` is an
element $`b` of $`\mathcal{O}`, and the Taylor series of $`x` and $`y` are a normalized
parametrization of $`y^2 + bxy = x^3 + x` with coefficient read through
$`\mathcal{O} \hookrightarrow R` (a ring homomorphism). So the base-change lemmas of
{name}`TauCeti.IsNormalizedCubicParametrization` apply with $`f` the inclusion of $`\mathcal{O}`;
for the formal group law $`\hat{E}^y_b = \mathfrak{y}_b \bullet \hat{E}_b` over $`\mathcal{O}` of
$`y^2 + bxy = x^3 + x` in the parameter $`y`:

* $`\hat{E}^y_C`, read through $`\iota`, is the base change of $`\hat{E}^y_b`, and $`y` is its
  exponential ({name (full := TauCeti.IsNormalizedCubicParametrization.eq_exp_map)}`eq_exp_map`);
* $`\eta = \mathfrak{y}_b^{-1}(y)` and $`x = \mathfrak{x}_b(y)`, with $`\mathfrak{y}_b^{-1}` and
  $`\mathfrak{x}_b` series with coefficients in $`\mathcal{O}`, where $`\eta` is the exponential of
  the law $`\hat{E}_C` in the standard parameter
  ({name (full := TauCeti.IsNormalizedCubicParametrization.exp_formalGroup_eq_subst)}`exp_formalGroup_eq_subst`,
  {name (full := TauCeti.IsNormalizedCubicParametrization.eq_subst_map)}`eq_subst_map`);
* $`d/dz` is carried by $`G \mapsto G(y)` from the invariant derivation of $`\hat{E}^y_b` over
  $`\mathcal{O}`
  ({name (full := TauCeti.IsNormalizedCubicParametrization.derivative_subst_map)}`derivative_subst_map`);
* $`\mathcal{O}[[\eta]] = \mathcal{O}[[y]]`.

So the ring $`\mathcal{O}[[y]]` of
{name}`PeriodPair.IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall` is the ring
of functions over $`\mathcal{O}` of the formal group law of $`y^2 + bxy = x^3 + x`, written in the
logarithm coordinate $`z`.

## Main results

* {forward}`PeriodPair.IsCMLattice.isNormalizedCubicParametrization_unitClosedBall`: the Taylor
  series of $`x` and $`y` parametrize $`y^2 + bxy = x^3 + x` with $`b = \iota a_1 \in \mathcal{O}`.
* {forward}`PeriodPair.IsCMLattice.substSubring_exp_formalGroup_unitClosedBall`:
  $`\mathcal{O}[[\eta]] = \mathcal{O}[[y]]`.
-/

public section

open PowerSeries TauCeti WeierstrassCurve

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {R : Type*} [SeminormedCommRing R] [NormOneClass R]
  [NormMulClass R] [IsUltrametricDist R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- *The parametrization of a CM lattice is defined over the integers.* For a CM lattice with
$`d \equiv 7 \pmod 8` squarefree and {lean}`ι : ℂ →+* R` into an ultrametric $`\mathbb{Q}`-algebra
with multiplicative norm, {lean}`ι a₁` is an element $`b` of the closed unit ball $`\mathcal{O}` of
{lean}`R`, and the Taylor series of the translated coordinates, read through {lean}`ι`, are a
normalized parametrization of $`y^2 + bxy = x^3 + x` with $`b` read through the inclusion
$`\mathcal{O} \hookrightarrow R` (a ring homomorphism). -/
theorem IsCMLattice.isNormalizedCubicParametrization_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) (ι : ℂ →+* R) :
    IsNormalizedCubicParametrization ((Subring.unitClosedBall R).subtype
        ⟨ι a₁, Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)⟩)
      ((taylorSeries (L.translatedX t) 0).map ι) ((taylorSeries (L.translatedY t a₁) 0).map ι) :=
  h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι

/-- *$`\mathcal{O}[[\eta]] = \mathcal{O}[[y]]` for a CM lattice.* In the setting of
{name}`PeriodPair.IsCMLattice.isNormalizedCubicParametrization_unitClosedBall`, the series in the
exponential $`\eta` of $`\hat{E}_C` with coefficients of norm at most $`1` are the series in the
Taylor series of $`y` with coefficients of norm at most $`1`. -/
theorem IsCMLattice.substSubring_exp_formalGroup_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) (ι : ℂ →+* R) :
    substSubring (Subring.unitClosedBall R) (orderTwoForm (ι a₁)).formalGroup.exp
        (orderTwoForm (ι a₁)).formalGroup.constantCoeff_exp =
      substSubring (Subring.unitClosedBall R) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y :=
  IsNormalizedCubicParametrization.substSubring_exp_formalGroup
    (b := ⟨ι a₁, Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)⟩)
    (h.isNormalizedCubicParametrization_unitClosedBall hd hsq ι)

end PeriodPair
