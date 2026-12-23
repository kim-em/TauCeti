/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.LaurentExpansion.Basic
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent substitution of Weierstrass generic coordinate expansions

Substituting a nonzero power series $`q \in K[\![X]\!]` with zero constant coefficient into the
Laurent expansions at infinity of the generic coordinates
{name (full := WeierstrassCurve.Affine.genericX)}`genericX` and
{name (full := WeierstrassCurve.Affine.genericY)}`genericY` evaluates them as $`q / w(q)` and
$`-1 / w(q)`.

## Main results

* {forward}`WeierstrassCurve.substAlgHom_functionFieldLaurentExpansion_genericY`: substituting $`q`
  into the Laurent expansion of {name (full := WeierstrassCurve.Affine.genericY)}`genericY` yields
  $`-1 / w(q)`.
* {forward}`WeierstrassCurve.substAlgHom_functionFieldLaurentExpansion_genericX`: substituting $`q`
  into the Laurent expansion of {name (full := WeierstrassCurve.Affine.genericX)}`genericX` yields
  $`q / w(q)`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

-- Not `@[simp]`: `W.functionFieldLaurentExpansion_genericY` already rewrites the inner argument.
/-- Evaluating the Laurent expansion of {name (full := WeierstrassCurve.Affine.genericY)}`genericY`
along substitution by a nonzero power series {lean}`q` with zero constant coefficient gives
$`-1 / w(q)`. -/
theorem substAlgHom_functionFieldLaurentExpansion_genericY {q : K⟦X⟧}
    (hq₀ : PowerSeries.constantCoeff q = 0) (hq : q ≠ 0) :
    TauCeti.LaurentSeries.substAlgHom hq₀ hq
        (W.functionFieldLaurentExpansion W.toAffine.genericY) =
      -1 / ofPowerSeries ℤ K (PowerSeries.subst q (formalW W)) := by
  rw [W.functionFieldLaurentExpansion_genericY_eq_div_formalW, map_div₀, map_neg, map_one,
    TauCeti.LaurentSeries.substAlgHom_coe]

-- Not `@[simp]`: `W.functionFieldLaurentExpansion_genericX` already rewrites the inner argument.
/-- Evaluating the Laurent expansion of {name (full := WeierstrassCurve.Affine.genericX)}`genericX`
along substitution by a nonzero power series {lean}`q` with zero constant coefficient gives
$`q / w(q)`. -/
theorem substAlgHom_functionFieldLaurentExpansion_genericX {q : K⟦X⟧}
    (hq₀ : PowerSeries.constantCoeff q = 0) (hq : q ≠ 0) :
    TauCeti.LaurentSeries.substAlgHom hq₀ hq
        (W.functionFieldLaurentExpansion W.toAffine.genericX) =
      ofPowerSeries ℤ K q / ofPowerSeries ℤ K (PowerSeries.subst q (formalW W)) := by
  rw [W.functionFieldLaurentExpansion_genericX_eq_div_formalW, map_div₀,
    TauCeti.LaurentSeries.substAlgHom_coe, TauCeti.LaurentSeries.substAlgHom_coe,
    PowerSeries.subst_X (.of_constantCoeff_zero' hq₀)]

end WeierstrassCurve
