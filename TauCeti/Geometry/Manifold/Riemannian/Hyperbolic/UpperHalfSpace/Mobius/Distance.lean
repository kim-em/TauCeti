/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic distance on $`\mathbb{H}^3` and the Möbius action

On hyperbolic three-space {forward_lean (ns := TauCeti.UpperHalfSpace)}`UpperHalfSpace ℂ`, with the
hyperbolic distance of {name}`TauCeti.UpperHalfSpace.instMetricSpace`, this file records that the
Möbius action of $`\operatorname{SL}(2, \mathbb{C})` and $`\operatorname{PSL}(2, \mathbb{C})` is
isometric, and that the vertical half-plane over the real axis is a copy of Mathlib's upper
half-plane $`\mathbb{H}`, with its distance and its action of $`\operatorname{SL}(2, \mathbb{R})`.
The latter keeps the hyperbolic geometry of $`\mathbb{H}^3` compatible with the two-dimensional
theory of Fuchsian groups built on {name}`UpperHalfPlane`.

## Main definitions

* {forward}`TauCeti.UpperHalfSpace.ofUpperHalfPlane`: the point $`(x, y)` of $`\mathbb{H}^3` over
  the real axis corresponding to $`x + i y \in \mathbb{H}`.

## Main results

* {lean}`open scoped MatrixGroups in IsIsometricSMul SL(2, ℂ) (TauCeti.UpperHalfSpace ℂ)` and
  {lean}`open scoped MatrixGroups in IsIsometricSMul PSL(2, ℂ) (TauCeti.UpperHalfSpace ℂ)`:
  the Möbius action is by isometries of the hyperbolic distance, so Mathlib's {name}`isometry_smul`
  and {name}`dist_smul` apply to it.
* {forward}`TauCeti.UpperHalfSpace.dist_ofUpperHalfPlane`: the slice
  {forward (full := TauCeti.UpperHalfSpace.ofUpperHalfPlane)}`ofUpperHalfPlane` preserves distance,
  so it is an isometric embedding of $`\mathbb{H}` into $`\mathbb{H}^3`.
* {forward}`TauCeti.UpperHalfSpace.ofUpperHalfPlane_smul`: the slice is equivariant for
  $`\operatorname{SL}(2, \mathbb{R})`, acting on $`\mathbb{H}^3` through
  $`\operatorname{SL}(2, \mathbb{R}) \to \operatorname{SL}(2, \mathbb{C})`.

## References

* A. F. Beardon, _The Geometry of Discrete Groups_, Springer GTM 91 (1983), Chapters 3 and 4
  (the Poincaré extension of a Möbius transformation is a hyperbolic isometry, and extends the
  action of $`\operatorname{SL}(2, \mathbb{R})` on the upper half-plane).
* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups Acting on Hyperbolic Space_, Springer (1998),
  Chapter 1.
-/

public section

open Matrix ComplexConjugate
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace TauCeti.UpperHalfSpace

/-- The Möbius action of $`\operatorname{SL}(2, \mathbb{C})` on $`\mathbb{H}^3` is by isometries of
the hyperbolic distance. -/
instance : IsIsometricSMul SL(2, ℂ) (UpperHalfSpace ℂ) where
  isometry_smul A := funext (slToIsom_apply A) ▸ IsometryClass.isometry (slToIsom A)

/-- The Möbius action of $`\operatorname{PSL}(2, \mathbb{C})` on $`\mathbb{H}^3` is by isometries of
the hyperbolic distance. -/
instance : IsIsometricSMul PSL(2, ℂ) (UpperHalfSpace ℂ) where
  isometry_smul g := funext (pslToIsom_apply g) ▸ IsometryClass.isometry (pslToIsom g)

/-- The point $`(x, y)` of $`\mathbb{H}^3`, over the real axis, corresponding to $`x + i y` in the
upper half-plane. -/
def ofUpperHalfPlane (z : ℍ) : UpperHalfSpace ℂ :=
  mk (WithLp.toLp 2 ((z.re : ℂ), z.im)) (by simpa using z.im_pos)

/-- The horizontal coordinate of {lean}`ofUpperHalfPlane z` is the real part of {lean}`z`. -/
@[simp]
theorem fst_ofUpperHalfPlane (z : ℍ) :
    (ofUpperHalfPlane z : WithLp 2 (ℂ × ℝ)).fst = z.re := by
  rw [ofUpperHalfPlane, coe_mk, WithLp.toLp_fst]

/-- The height of {lean}`ofUpperHalfPlane z` is the imaginary part of {lean}`z`. -/
@[simp]
theorem height_ofUpperHalfPlane (z : ℍ) : height (ofUpperHalfPlane z) = z.im := by
  rw [ofUpperHalfPlane, height_mk, WithLp.toLp_snd]

/-- The Euclidean distance of two points of the slice {name}`ofUpperHalfPlane` is the distance of
the corresponding complex numbers. -/
theorem dist_coe_ofUpperHalfPlane (z w : ℍ) :
    dist (ofUpperHalfPlane z : WithLp 2 (ℂ × ℝ)) (ofUpperHalfPlane w) = dist (z : ℂ) w := by
  rw [WithLp.prod_dist_eq_of_L2, Complex.dist_eq_re_im (z : ℂ)]
  simp [Complex.dist_eq_re_im, Real.dist_eq, sq_abs, Real.sq_sqrt, sq_nonneg]

/-- On the slice over the real axis the hyperbolic distance of $`\mathbb{H}^3` is Mathlib's
hyperbolic distance on $`\mathbb{H}`. -/
@[simp]
theorem dist_ofUpperHalfPlane (z w : ℍ) :
    dist (ofUpperHalfPlane z) (ofUpperHalfPlane w) = dist z w := by
  rw [dist_eq, UpperHalfPlane.dist_eq, dist_coe_ofUpperHalfPlane, height_ofUpperHalfPlane,
    height_ofUpperHalfPlane]

/-- The slice over the real axis is an isometric embedding of $`\mathbb{H}` into $`\mathbb{H}^3`. -/
theorem isometry_ofUpperHalfPlane : Isometry ofUpperHalfPlane :=
  Isometry.of_dist_eq dist_ofUpperHalfPlane

/-- The slice over the real axis is equivariant for $`\operatorname{SL}(2, \mathbb{R})`, which acts
on $`\mathbb{H}^3` through $`\operatorname{SL}(2, \mathbb{R}) \to \operatorname{SL}(2, \mathbb{C})`.
-/
theorem ofUpperHalfPlane_smul (g : SL(2, ℝ)) (z : ℍ) :
    ofUpperHalfPlane (g • z) = g.map Complex.ofRealHom • ofUpperHalfPlane z := by
  have hg : g • z = SpecialLinearGroup.mapGL ℝ g • z := rfl
  have hJ : denom (g.map Complex.ofRealHom) (ofUpperHalfPlane z) =
      Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ g) z) := by
    simp [denom_def, UpperHalfPlane.denom, Complex.normSq_apply]
    ring
  refine ext_fst_height ?_ ?_
  · rw [fst_ofUpperHalfPlane, fst_smul, hJ, height_ofUpperHalfPlane, fst_ofUpperHalfPlane, hg,
      UpperHalfPlane.re_smul, Complex.div_re, ← add_div]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    ring
  · rw [height_ofUpperHalfPlane, height_smul, hJ, height_ofUpperHalfPlane, hg,
      UpperHalfPlane.im_smul_eq_div_normSq]
    simp

end TauCeti.UpperHalfSpace
