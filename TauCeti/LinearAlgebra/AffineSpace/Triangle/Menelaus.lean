/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.AffineSpace.Triangle.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Menelaus' theorem

Let $`t` be a triangle with vertices $`P_0`, $`P_1`, $`P_2` in an affine space over a field $`k`,
and let $`r : \operatorname{Fin} 3 \to k`. As in Mathlib's Ceva theorem
({name (scope := "Mathlib.LinearAlgebra.AffineSpace.Ceva")}`Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap`),
the point dividing the side opposite $`P_i` with parameter $`r_i` is $`D_i` =
{name}`AffineMap.lineMap` applied to $`P_{i+1}`, $`P_{i+2}` and $`r_i`, that is,
$`P_{i+1} + r_i (P_{i+2} - P_{i+1})`, with indices modulo $`3`. Menelaus' theorem says that $`D_0`,
$`D_1`, $`D_2` are collinear exactly when $`r_0 r_1 r_2 = -(1 - r_0) (1 - r_1) (1 - r_2)`.

## Main statements

* {forward}`Affine.Triangle.collinear_range_lineMap_iff_prod_eq_neg_prod_one_sub`: Menelaus' theorem
  for a triangle of an affine space over a field.

## Implementation notes

The proof reads the three points in the affine chart
$`(s, u) \mapsto P_0 + s (P_1 - P_0) + u (P_2 - P_0)` of the plane of the triangle
({name}`TauCeti.triangleChart`), which is injective because the vertices are affinely independent.
In the chart the points are $`(1 - r_0, r_0)`, $`(0, 1 - r_1)` and $`(r_2, 0)`, and the determinant
of their difference vectors is $`(1 - r_0) (1 - r_1) (1 - r_2) + r_0 r_1 r_2`.

## References

* R. Schultz, _Essential Concepts of Projective Geometry_, Exercise 2 of Section II.3,
  pp. 23–24 (with the point $`q` of $`ac` written as $`a + u(c - a)`; in that convention the middle
  factor of the product is $`(1 - u)/u`, not the printed $`u/(1 - u)`: the points with
  $`t = v = 2`, $`u = 4/3` are collinear, and the printed product is $`-16`), and Exercise 1 there
  (the determinant criterion).
-/

public section

open AffineMap

namespace Affine.Triangle

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- *Menelaus' theorem* for a triangle of an affine space over a field: the points
{lean}`fun i : Fin 3 ↦ AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)` dividing the
three sides are collinear exactly when {lean}`∏ i, r i = -∏ i, (1 - r i)`. -/
theorem collinear_range_lineMap_iff_prod_eq_neg_prod_one_sub
    (t : Triangle k P) (r : Fin 3 → k) :
    Collinear k (Set.range fun i : Fin 3 ↦
        lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) ↔
      ∏ i, r i = -∏ i, (1 - r i) := by
  let f := TauCeti.triangleChart k (t.points 0) (t.points 1) (t.points 2)
  -- The vertices of the standard triangle of the chart.
  let e : Fin 3 → k × k := ![(0, 0), (1, 0), (0, 1)]
  have hfe : f ∘ e = t.points := by
    funext i
    fin_cases i <;> simp [f, e]
  have hp : t.points = ![t.points 0, t.points 1, t.points 2] := (FinVec.etaExpand_eq _).symm
  have hf : Function.Injective f := TauCeti.triangleChart_injective (by
    rw [← hp]
    exact t.independent)
  have hD : (fun i : Fin 3 ↦ lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) =
      f ∘ fun i ↦ lineMap (e (i + 1)) (e (i + 2)) (r i) := by
    funext i
    simp only [← hfe, Function.comp_apply, apply_lineMap]
  have hx : (fun i : Fin 3 ↦ lineMap (e (i + 1)) (e (i + 2)) (r i)) =
      ![(1 - r 0, r 0), (0, 1 - r 1), (r 2, 0)] := by
    funext i
    fin_cases i <;> simp [e, lineMap_apply_module]
  rw [collinear_iff_not_affineIndependent, hD, f.affineIndependent_iff hf, hx,
    TauCeti.affineIndependent_iff_det_ne_zero, not_not, Fin.prod_univ_three, Fin.prod_univ_three]
  -- The determinant of the difference vectors is `∏ i, (1 - r i) + ∏ i, r i`.
  constructor <;> intro h <;> linear_combination h

end Affine.Triangle
