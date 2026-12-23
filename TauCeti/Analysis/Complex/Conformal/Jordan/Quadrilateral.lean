/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homotopy.Cube.BoundaryGluing
import TauCeti.Topology.Homotopy.Cube.Radius
import scripts.DocRoles

set_option doc.verso true

/-!
# Four-sided Jordan domains in the plane

Four injective paths $`\operatorname{top}`, a {name}`Path` from $`a` to $`b`, $`\operatorname{bot}`,
a {name}`Path` from $`c` to $`d`, $`\operatorname{left}`, a {name}`Path` from $`a` to $`c`, and
$`\operatorname{right}`, a {name}`Path` from $`b` to $`d` in $`\mathbb{C}` whose opposite edges are
disjoint and whose adjacent edges meet only at their shared corners form a Jordan curve, and the
closed domain $`\operatorname{filledHull}(C)` they enclose is homeomorphic to the unit square
$`I \times I` by a homeomorphism restricting to the four given paths along the four sides
({forward}`TauCeti.exists_homeomorph_unitInterval_prod_filledHull`).

## The argument

The square-to-disc homeomorphism {name}`TauCeti.squareHomeomorphClosedBall` identifies $`I \times I`
with $`\operatorname{closedBall}(0 : \mathbb{C}, 1)`, carrying the boundary
{name}`TauCeti.squareBoundary` onto the unit circle $`\operatorname{sphere}(0 : \mathbb{C}, 1)`
({name}`TauCeti.norm_squareHomeomorphClosedBall_eq_one_iff`). Gluing the four paths along the four
closed sides of $`I \times I` ({name}`TauCeti.exists_homeomorph_squareBoundary`) gives a
homeomorphism from {name}`TauCeti.squareBoundary` onto $`C`. Transferring to
$`\operatorname{sphere}(0 : \mathbb{C}, 1)` supplies the boundary data for the prescribed-boundary
Schoenflies theorem ({name}`Homeomorph.exists_homeomorph_sphere_eq`), whose extension restricts to
the required homeomorphism $`I \times I \simeq_{t} \operatorname{filledHull}(C)`.

## Main results

* {forward}`TauCeti.exists_homeomorph_unitInterval_prod_filledHull`: a four-sided Jordan domain in
  $`\mathbb{C}` is homeomorphic to $`I \times I` with prescribed boundary paths along the four
  sides.

## References

* A. Schoenflies, _Beiträge zur Theorie der Punktmengen. III_, Math. Ann. 62 (1906), 286–328.
* E. E. Moise, _Geometric Topology in Dimensions 2 and 3_, Springer GTM 47 (1977), Chapter 10.
-/

public section

noncomputable section

open Function Metric Set Topology unitInterval

namespace TauCeti

/-- *Four-sided Jordan domains are homeomorphic to the unit square.* Given four injective paths
{lean}`top : Path a b`, {lean}`bot : Path c d`, {lean}`left : Path a c`, and
{lean}`right : Path b d` in $`\mathbb{C}` whose opposite edges are disjoint and whose adjacent edges
meet only at their shared endpoints, the union of their ranges is a Jordan curve, and there is a
homeomorphism from $`I \times I` onto its filled hull restricting to {lean}`top`, {lean}`bot`,
{lean}`left`, and {lean}`right` along the four sides of the square. -/
theorem exists_homeomorph_unitInterval_prod_filledHull {a b c d : ℂ}
    {top : Path a b} {bot : Path c d} {left : Path a c} {right : Path b d}
    (htop : Injective top) (hbot : Injective bot)
    (hleft : Injective left) (hright : Injective right)
    (htb : Disjoint (range top) (range bot)) (hlr : Disjoint (range left) (range right))
    (htl : range top ∩ range left = {a}) (htr : range top ∩ range right = {b})
    (hbl : range bot ∩ range left = {c}) (hbr : range bot ∩ range right = {d}) :
    IsJordanCurve (range top ∪ range bot ∪ range left ∪ range right) ∧
      ∃ Φ : I × I ≃ₜ filledHull (range top ∪ range bot ∪ range left ∪ range right),
        (∀ s : I, (Φ (s, 0) : ℂ) = top s) ∧
        (∀ s : I, (Φ (s, 1) : ℂ) = bot s) ∧
        (∀ t : I, (Φ (0, t) : ℂ) = left t) ∧
        (∀ t : I, (Φ (1, t) : ℂ) = right t) := by
  obtain ⟨ψ, hψ_top, hψ_bot, hψ_left, hψ_right⟩ := exists_homeomorph_squareBoundary
    htop hbot hleft hright htb hlr htl htr hbl hbr
  -- Restrict `squareHomeomorphClosedBall` to a boundary homeomorphism `∂(I × I) ≃ₜ S¹`.
  have hfin : Module.finrank ℝ ℂ = 2 := by simp [Complex.finrank_real_complex]
  let sq : (I × I) ≃ₜ closedBall (0 : ℂ) 1 := squareHomeomorphClosedBall hfin
  let eQ : squareBoundary ≃ₜ sphere (0 : ℂ) 1 := squareBoundaryHomeomorphSphere hfin
  let φ : sphere (0 : ℂ) 1 ≃ₜ ↥(range top ∪ range bot ∪ range left ∪ range right) :=
    eQ.symm.trans ψ
  have hC : IsJordanCurve (range top ∪ range bot ∪ range left ∪ range right) :=
    (isJordanCurve_sphere 0 one_pos).of_homeomorph φ
  obtain ⟨e, heφ, -, -, heCB⟩ := φ.exists_homeomorph_sphere_eq
  let Φ : I × I ≃ₜ filledHull (range top ∪ range bot ∪ range left ∪ range right) :=
    sq.trans ((e.image (closedBall 0 1)).trans (Homeomorph.setCongr heCB))
  have hΦb (p : I × I) (hp : p ∈ squareBoundary) : (Φ p : ℂ) = ψ ⟨p, hp⟩ := by
    have hcoe : (Φ p : ℂ) = e (sq p) := by
      simp [Φ, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
    have hQ : (sq p : ℂ) = (eQ ⟨p, hp⟩ : ℂ) :=
      (coe_squareBoundaryHomeomorphSphere_apply hfin ⟨p, hp⟩).symm
    rw [hcoe, hQ, heφ (eQ ⟨p, hp⟩)]
    simp [φ]
  refine ⟨hC, Φ, ?_, ?_, ?_, ?_⟩
  · intro s; exact (hΦb (s, 0) (by simp)).trans (hψ_top s (by simp))
  · intro s; exact (hΦb (s, 1) (by simp)).trans (hψ_bot s (by simp))
  · intro t; exact (hΦb (0, t) (by simp)).trans (hψ_left t (by simp))
  · intro t; exact (hΦb (1, t) (by simp)).trans (hψ_right t (by simp))

end TauCeti
