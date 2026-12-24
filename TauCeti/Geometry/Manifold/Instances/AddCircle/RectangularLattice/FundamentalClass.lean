/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.Degree.Homological
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental class of the Riemann surface $`\mathbb{C} / (p\mathbb{Z} + qi\mathbb{Z})`

For positive periods $`p` and $`q`, the torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` is the Riemann surface
$`\mathbb{C} / \Lambda`, $`\Lambda = p\mathbb{Z} + qi\mathbb{Z}`, through
$`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`
({name}`TauCeti.rectangularLatticeQuotientAddEquiv`). The integral second homology of the torus
carries two classes of interest: the fundamental class $`[\mathbb{C} / \Lambda]` of the complex
orientation, and the ordered cross product
$`[\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / q\mathbb{Z}]` of the circuit classes of the two
circles ({name}`TauCeti.addCircleProdFundamentalClass`). This file compares them: the first is minus
the second
({forward}`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`).

* *Orientations.* The derivative of
  $`\mathbb{C} / \Lambda \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` is
  $`z \mapsto (\operatorname{Re} z, \operatorname{Im} z)`
  ({name}`TauCeti.hasMFDerivAt_rectangularLatticeQuotientAddEquiv`), which sends the basis $`(1, i)`
  of $`\mathbb{C}` to the standard frame $`((1, 0), (0, 1))` of $`\mathbb{R} \times \mathbb{R}`. So
  the isomorphism carries the complex orientation of $`\mathbb{C} / \Lambda` to the product
  $`(\partial_s, \partial_t)` of the positive orientations of the circles, those on which their time
  forms are positive
  ({forward}`TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`), and it carries
  fundamental class to fundamental class
  ({name}`Diffeomorph.mapFundamentalClass_toHomologicalOrientation`).
* *The sign.* The positive orientation of a circle has fundamental class minus its circuit class
  ({name}`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`), and the product of
  the orientations of a circle and a compact $`(n + 1)`-manifold $`Y` has fundamental class
  $`(-1)^n [\mathbb{R} / p\mathbb{Z}] \times [Y]`
  ({name}`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`). For $`Y` the
  circle $`\mathbb{R} / q\mathbb{Z}`, $`n = 0` and $`[Y] = -[\mathbb{R} / q\mathbb{Z}]`, so the
  orientation $`(\partial_s, \partial_t)` has fundamental class
  $`-([\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / q\mathbb{Z}])`. The sign is that of the two
  odd-dimensional factors, the Koszul sign relating the cross product of local orientations to the
  ordered product of orientations.

## Main results

* {forward}`TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`: the isomorphism
  $`\mathbb{C} / \Lambda \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` preserves
  the complex orientation and the product of the positive orientations of the circles.
* {forward}`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`:
  it sends the fundamental class $`[\mathbb{C} / \Lambda]` to
  $`-([\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / q\mathbb{Z}])`.
* TauCeti.
  {forward (full := TauCeti.singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass)}`singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass`:
  so the torus $`(s, t) \mapsto (s, \gamma t)` over a loop $`\gamma`, parametrized by
  $`\mathbb{C} / \Lambda` with the reversed complex orientation, has class
  $`[\mathbb{R} / p\mathbb{Z}] \times \gamma_*[\mathbb{R} / q\mathbb{Z}]`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (orientations and fundamental classes) and Section 3.B (the cross product).
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori $`\mathbb{C} / \Lambda` as Riemann surfaces).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- *The identification
$`\mathbb{C} / (p\mathbb{Z} + qi\mathbb{Z}) \simeq \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`
preserves orientation.* At every point it carries the complex orientation of
$`\mathbb{C} / \Lambda`, that of the real basis $`(1, i)`, to the product of the positive
orientations of the two circles, that of the frame $`(\partial_s, \partial_t)`. -/
theorem isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv
    (x : ℂ ⧸ rectangularLattice p q) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex
        (finCongr (by simp)))
      ((AddCircle.orientation p).prod (AddCircle.orientation q))
      (rectangularLatticeQuotientAddEquiv p q) x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The derivative `z ↦ (Re z, Im z)` sends the basis `(1, i)` to the standard frame of `ℝ × ℝ`.
  have hb (i : Fin 2) : (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) (Complex.basisOneI i) =
      Module.Basis.finTwoProd ℝ i := by
    fin_cases i <;> simp [Complex.coe_basisOneI]
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (Complex.basisOneI :
      Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (z : ℂ ⧸ rectangularLattice p q)))
    (Module.Basis.finTwoProd ℝ)
    fun i ↦ (hasMFDerivAt_rectangularLatticeQuotientAddEquiv p q z).mfderiv ▸ hb i,
    orientationAt_reindex_complexManifoldOrientation_complex,
    AddCircle.orientationAt_orientation_prod_orientation]
  -- Both frames are positive: `Complex.orientation` is the orientation of `(1, i)`.
  exact iff_of_true rfl rfl

/-- *The fundamental class of $`\mathbb{C} / (p\mathbb{Z} + qi\mathbb{Z})` is minus the class of the
parameter torus.* The identification $`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`
of $`\mathbb{C} / \Lambda` with $`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` sends
the integral fundamental class of the complex orientation to
$`-([\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / q\mathbb{Z}])`, minus the ordered cross product
of the circuit classes of the two circles. -/
theorem singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass
    (n : ℕ∞ω) :
    ContinuousMap.singularHomologyMap ℤ 2
        (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap
        ((complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)).intFundamentalClass
          Complex.finrank_real_complex) =
      -addCircleProdFundamentalClass p q := by
  -- The orientation of the torus is read in the charts of the product of the circle charts.
  let := chartedSpaceProd ℝ ℝ (AddCircle p) (AddCircle q)
  -- The diffeomorphism preserves orientation, so it carries `[ℂ ⧸ Λ]` to the fundamental class of
  -- the product of the positive orientations of the circles.
  have key :=
    (rectangularLatticeQuotientDiffeomorph p q 1).mapFundamentalClass_toHomologicalOrientation
    (n := 1) Complex.finrank_real_complex (by simp)
    ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex (finCongr (by simp)))
    ((AddCircle.orientation p).prod (AddCircle.orientation q)) one_ne_zero fun x ↦ by
      rw [coe_rectangularLatticeQuotientDiffeomorph]
      exact isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv p q x
  rw [← complexHomologicalOrientation_def] at key
  -- That class is `-([ℝ / pℤ] × [ℝ / qℤ])`.
  have h :=
    AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_orientation p q
      (by simp)
  rw [HomologicalOrientation.intFundamentalClass_def, ← key,
    HomologicalOrientation.map_uliftIntIso_mapFundamentalClass] at h
  have hΦ : (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap =
      (rectangularLatticeQuotientDiffeomorph p q 1).toHomeomorph.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [hΦ, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact h

/-- *The class of a torus over a loop.* For a continuous loop
$`\gamma : \mathbb{R} / q\mathbb{Z} \to Y`, the torus $`(s, t) \mapsto (s, \gamma t)` in
$`(\mathbb{R} / p\mathbb{Z}) \times Y`, parametrized by $`\mathbb{C} / (p\mathbb{Z} + qi\mathbb{Z})`
through $`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])` and oriented opposite to the
complex orientation, has class
$`[\mathbb{R} / p\mathbb{Z}] \times \gamma_*[\mathbb{R} / q\mathbb{Z}]`, the cross product of the
circuit class of the first circle with the image of the circuit class of the second. -/
theorem
    singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass
    {Y : Type} [TopologicalSpace Y] (γ : C(AddCircle q, Y)) (n : ℕ∞ω) :
    ContinuousMap.singularHomologyMap ℤ 2 (((ContinuousMap.id (AddCircle p)).prodMap γ).comp
        (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap)
        ((-complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)).intFundamentalClass
          Complex.finrank_real_complex) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2 rfl
        (AddCircle.fundamentalClass p)
        (ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass q)) := by
  have h := congrArg
    (ContinuousMap.singularHomologyMap ℤ 2 ((ContinuousMap.id (AddCircle p)).prodMap γ))
    (singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass p q n)
  rw [map_neg, addCircleProdFundamentalClass_def,
    TopCat.singularHomologyCrossBilinear_naturality_right] at h
  rw [HomologicalOrientation.intFundamentalClass_neg]
  -- Term mode: the class `[ℂ ⧸ Λ]` is read in `H₂` through `singularHomologyFunctor`, the map
  -- `singularHomologyMap` through `singularChains`, and the two agree only after unfolding.
  exact (map_neg _ _).trans
    (neg_eq_iff_eq_neg.2 ((ContinuousMap.singularHomologyMap_comp _ _ _).trans h))

end TauCeti
