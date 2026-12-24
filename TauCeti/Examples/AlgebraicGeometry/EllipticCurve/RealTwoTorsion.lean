/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

set_option doc.verso true

/-!
# Real two-torsion and the real doubling quotient in both sign cases

Two curves over $`\mathbb{R}` show both values of {name}`WeierstrassCurve.realComponentCount`:

* $`y^2 = x^3 - x` has $`\Delta = 64 > 0`: the cubic $`x^3 - x` has the three real roots $`-1`, $`0`
  and $`1`, so $`E(\mathbb{R})[2]` has four elements and $`E(\mathbb{R}) / 2 E(\mathbb{R})` has two;
* $`y^2 = x^3 + 1` has $`\Delta = -432 < 0`: the cubic $`x^3 + 1` has the single real root $`-1`, so
  $`E(\mathbb{R})[2] = \{O, (-1, 0)\}` has two elements and $`E(\mathbb{R}) / 2 E(\mathbb{R})` is
  trivial.
-/

public section

namespace TauCeti.Examples.RealTwoTorsion

open WeierstrassCurve

/-! ## $`y^2 = x^3 - x`: two real components -/

/-- The curve $`y^2 = x^3 - x` has discriminant $`64`. -/
lemma Δ_shortCurve_neg_one_zero : (shortCurve (-1 : ℝ) 0).Δ = 64 := by
  rw [Δ_of_isShortNF]
  norm_num

instance : (shortCurve (-1 : ℝ) 0).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [Δ_shortCurve_neg_one_zero]; norm_num)⟩

example : Nat.card (Submodule.torsionBy ℤ (shortCurve (-1 : ℝ) 0).toAffine.Point 2) = 4 := by
  rw [natCard_torsionBy_two_eq_two_mul_realComponentCount,
    realComponentCount_of_pos (by rw [Δ_shortCurve_neg_one_zero]; norm_num)]

example : (nsmulAddMonoidHom (α := (shortCurve (-1 : ℝ) 0).toAffine.Point) 2).range.index = 2 := by
  rw [index_range_nsmul_two_eq_realComponentCount,
    realComponentCount_of_pos (by rw [Δ_shortCurve_neg_one_zero]; norm_num)]

/-! ### $`y^2 = x^3 + 1`: one real component -/

/-- The curve $`y^2 = x^3 + 1` has discriminant $`-432`. -/
lemma Δ_shortCurve_zero_one : (shortCurve (0 : ℝ) 1).Δ = -432 := by
  rw [Δ_of_isShortNF]
  norm_num

instance : (shortCurve (0 : ℝ) 1).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [Δ_shortCurve_zero_one]; norm_num)⟩

example : Nat.card (Submodule.torsionBy ℤ (shortCurve (0 : ℝ) 1).toAffine.Point 2) = 2 := by
  rw [natCard_torsionBy_two_eq_two_mul_realComponentCount,
    realComponentCount_of_nonpos (by rw [Δ_shortCurve_zero_one]; norm_num)]

example : (nsmulAddMonoidHom (α := (shortCurve (0 : ℝ) 1).toAffine.Point) 2).range.index = 1 := by
  rw [index_range_nsmul_two_eq_realComponentCount,
    realComponentCount_of_nonpos (by rw [Δ_shortCurve_zero_one]; norm_num)]

end TauCeti.Examples.RealTwoTorsion
