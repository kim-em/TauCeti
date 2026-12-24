/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Cube
public import TauCeti.Analysis.Sobolev.Wkp.BrambleHilbert
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bramble–Hilbert lemma on cubes and simplices

The Bramble–Hilbert lemma {name}`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le`
holds on a bounded open set $`\Omega \subseteq \mathbb{R}^n` star-convex about every point of a ball
of radius $`\rho > 0`, with $`\operatorname{diam} \Omega \le \gamma \rho`, and bounds the error of
the averaged Taylor polynomial $`Q^m u` of degree $`m` of $`u \in W^{m+1,p}(\Omega)` by

$`|u - Q^m u|_{j,p} \le n^j (4\gamma)^n / (m+1-j)! \cdot (\operatorname{diam} \Omega)^{m+1-j} \cdot |u|_{m+1,p}`

for $`j \le m` and $`1 \le p \le \infty`. This file instantiates it on the two kinds of cells used
by finite elements, where the geometric hypotheses can be read off.

* An open cube of half-side $`r`, in any orientation, is convex and contains the ball of radius $`r`
  about its centre, and its diameter is at most $`2 \sqrt{n} r`. Its chunkiness is therefore at most
  $`2 \sqrt{n}`, so the constant depends on $`n`, $`m` and $`j` alone
  ({forward}`TauCeti.Examples.BrambleHilbert.seminorm_sub_averagedTaylorPolynomialL_cube_le`).
* An open $`n`-simplex $`K` of $`\mathbb{R}^n` is convex and contains its inscribed ball, of radius
  the inradius $`r_K`, so its chunkiness is at most $`h_K / r_K`, where $`h_K` is its diameter
  ({forward}`TauCeti.Examples.BrambleHilbert.seminorm_sub_averagedTaylorPolynomialL_cellOpen_le`).

In both cases the averaged Taylor polynomial is taken against the normalized bump of the
inscribed ball, the constant does not depend on the exponent $`p`, the Haar measure, or the
position and size of the cell, and it depends on the shape of the cell only through the
chunkiness.

## References

* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer (2008), Lemma 4.3.8.
-/

public section

open MeasureTheory Metric
open scoped ENNReal Nat

namespace TauCeti.Examples.BrambleHilbert

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Cube

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- *The Bramble–Hilbert lemma on a cube.* Let $`\Omega \subseteq \mathbb{R}^n` be the open cube
{lean}`b.cube c r` of half-side $`r > 0` and centre {lean}`c`, with edges parallel to an orthonormal
basis {lean}`b`, and let $`Q^m u` be the averaged Taylor polynomial of degree {lean}`m` of
$`u \in W^{m+1,p}(\Omega)`, $`1 \le p \le \infty`, against the normalized bump of the ball of radius
{lean}`r` about {lean}`c`. Then for every $`j \le m`,
$`|u - Q^m u|_{j,p} \le n^j (8 \sqrt{n})^n / (m+1-j)! \cdot (2 \sqrt{n} r)^{m+1-j} \cdot |u|_{m+1,p}`.
-/
theorem seminorm_sub_averagedTaylorPolynomialL_cube_le
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (c : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : 0 < r) {j m : ℕ} (hj : j ≤ m)
    (u : Wkp μ ⟨b.cube c r, b.isOpen_cube c r⟩ p (m + 1)) :
    Wkp.seminorm (m + 1) j (hj.trans m.le_succ)
        (u - Wkp.averagedTaylorPolynomialL (b.isBounded_cube c r) (m + 1) m
          ((ballBump c hr).normed μ) ((ballBump c hr).contDiff_normed)
          ((ballBump c hr).hasCompactSupport_normed) u) ≤
      Fintype.card ι ^ j * (8 * √(Fintype.card ι)) ^ Fintype.card ι / ((m + 1 - j)! : ℝ) *
        (2 * √(Fintype.card ι) * r) ^ (m + 1 - j) *
          Wkp.seminorm (m + 1) (m + 1) le_rfl u := by
  have hdiam := b.diam_cube_le c hr.le
  rw [finrank_euclideanSpace] at hdiam
  refine (Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le (b.isBounded_cube c r) hr
    (fun y hy ↦ (b.convex_cube c r).starConvex (b.ball_subset_cube c r hy))
    hdiam hj u).trans ?_
  rw [show 4 * (2 * √(Fintype.card ι : ℝ)) = 8 * √(Fintype.card ι) by ring]
  gcongr
  exact hdiam

end Cube

section Simplex

variable {n : ℕ} [NeZero n]

/-- *The Bramble–Hilbert lemma on a simplex.* Let $`\Omega \subseteq \mathbb{R}^n` be the open
{lean}`n`-simplex {lean}`K`, of diameter $`h_K` and inradius $`r_K`, and let $`Q^m u` be the
averaged Taylor polynomial of degree {lean}`m` of $`u \in W^{m+1,p}(\Omega)`, $`1 \le p \le \infty`,
against the normalized bump of the inscribed ball. Then for every $`j \le m`,
$`|u - Q^m u|_{j,p} \le n^j (4 h_K / r_K)^n / (m+1-j)! \cdot h_K^{m+1-j} \cdot |u|_{m+1,p}`. -/
theorem seminorm_sub_averagedTaylorPolynomialL_cellOpen_le
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {j m : ℕ} (hj : j ≤ m)
    (u : Wkp μ K.cellOpen p (m + 1)) :
    Wkp.seminorm (m + 1) j (hj.trans m.le_succ)
        (u - Wkp.averagedTaylorPolynomialL
          (by simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior) (m + 1) m
          ((ballBump K.incenter K.inradius_pos).normed μ)
          ((ballBump K.incenter K.inradius_pos).contDiff_normed)
          ((ballBump K.incenter K.inradius_pos).hasCompactSupport_normed) u) ≤
      n ^ j * (4 * (K.cellDiam / K.inradius)) ^ n / ((m + 1 - j)! : ℝ) *
        K.cellDiam ^ (m + 1 - j) * Wkp.seminorm (m + 1) (m + 1) le_rfl u := by
  have hspan := K.affineSpan_eq_top finrank_euclideanSpace_fin
  have hdiam := K.diam_cellOpen (K.cellOpen_nonempty hspan)
  have key := Wkp.seminorm_sub_averagedTaylorPolynomialL_ballBump_le
    (by simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior) K.inradius_pos
    (fun y hy ↦ K.convex_cellOpen.starConvex (K.ball_subset_cellOpen hspan hy))
    (hdiam.trans (div_mul_cancel₀ _ K.inradius_pos.ne').symm).le hj u
  rwa [hdiam, Fintype.card_fin] at key

end Simplex

end TauCeti.Examples.BrambleHilbert
