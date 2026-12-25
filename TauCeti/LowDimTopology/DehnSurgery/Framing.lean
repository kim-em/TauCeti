/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.DehnSurgery.Slope
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Framing a parametrized torus, and the boundary torus of a knot exterior

A parametrization $`e : S^1 \times S^1 \simeq_{t} Y` of a torus $`Y` frames it: the classes of the
two coordinate circles $`t \mapsto e(\exp(2\pi i t), 1)` and $`t \mapsto e(1, \exp(2\pi i t))` form
an ordered basis of $`H_1(Y; \mathbb{Z})`, by the computation
{name}`TauCeti.circleProdFirstHomologyEquiv` of the first homology of a parametrized torus. This
file builds that framed boundary torus, {forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph` $`e`,
whose meridian is the first coordinate circle and whose longitude is the second, and computes its
coordinates: the class of the $`(p, q)` curve $`t \mapsto e(\exp(2\pi i p t), \exp(2\pi i q t))` has
$`(\mu, \lambda)`-coordinates $`(p, q)`. So that class is primitive exactly when $`p` and $`q` are
coprime, and then its slope has value $`p / q`. This is the convention of the Dehn-surgery slopes:
the slope $`p / q` is the class of $`p \cdot \mu + q \cdot \lambda`, realized by an explicit curve
on the torus.

Applied to a solid torus neighbourhood $`\Phi : D^2 \times S^1 \to X` of a knot in a Hausdorff
space, with the parametrization {name}`TauCeti.IsSolidTorusNeighborhood.exteriorFrontierHomeomorph`
of the frontier of the knot exterior, this frames the boundary torus of the exterior by $`\Phi`
({forward}`TauCeti.IsSolidTorusNeighborhood.framedBoundaryTorus`). Its meridian is the boundary
$`t \mapsto \Phi(\exp(2\pi i t), 1)` of a disc fibre of the solid torus, and its longitude is the
push-off $`t \mapsto \Phi(1, \exp(2\pi i t))` of the knot. This is the framed torus along which a
Dehn filling of the exterior is specified by a slope. The longitude determined by $`\Phi` is
generally not the preferred (Seifert) longitude. Under vanishing first and second integral homology
of the ambient space,
{name (scope := "TauCeti.LowDimTopology.DehnSurgery.SeifertFraming")}`TauCeti.IsSolidTorusNeighborhood.preferredFramedBoundaryTorus`
in {module -checked}`TauCeti.LowDimTopology.DehnSurgery.SeifertFraming` constructs the preferred
framing $`(\mu, \lambda - n \cdot \mu)`, where $`n` is the framing number of $`\Phi`.

## Main definitions

* {forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph` $`e`: the torus $`Y` framed by the
  parametrization $`e`.
* {forward}`TauCeti.FramedBoundaryTorus.torusCurveClass` of $`e`, $`p` and $`q`: the class in
  $`H_1(Y; \mathbb{Z})` of the $`(p, q)` curve $`t \mapsto e(\exp(2\pi i p t), \exp(2\pi i q t))`.
* {forward}`TauCeti.IsSolidTorusNeighborhood.framedBoundaryTorus`: the boundary torus of a knot
  exterior, framed by the solid torus neighbourhood.

## Main results

* {forward}`TauCeti.FramedBoundaryTorus.coord_torusCurveClass`: the class of the $`(p, q)` curve has
  coordinates $`(p, q)`.
* {forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph_basis_zero`,
  {forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph_basis_one`: the meridian and longitude classes
  are those of the two coordinate circles.
* {forward}`TauCeti.FramedBoundaryTorus.isPrimitive_torusCurveClass_iff`,
  {forward}`TauCeti.FramedBoundaryTorus.value_mk_torusCurveClass`: the $`(p, q)` curve is primitive
  exactly when $`p` and $`q` are coprime, and then has slope value $`p / q`.

## References

* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Section 2E (meridians and longitudes
  of a framed solid torus) and Section 9F (slopes $`p / q` on the boundary torus).
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap singularHomologyMap_torusClass)

open CategoryTheory unitInterval TauCeti.HurewiczOne

namespace TauCeti

namespace FramedBoundaryTorus

variable {Y : Type} [TopologicalSpace Y]

/-- The torus {lean}`Y` framed by a parametrization $`e : S^1 \times S^1 \simeq_{t} Y`: its meridian
and longitude are the classes in $`H_1(Y; \mathbb{Z})` of the two coordinate circles
$`t \mapsto e(\exp(2\pi i t), 1)` and $`t \mapsto e(1, \exp(2\pi i t))`
({forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph_basis_zero`,
{forward}`TauCeti.FramedBoundaryTorus.ofHomeomorph_basis_one`).

The body is exposed so that the carrier of the torus is {lean}`Y` for consumers, and hence that
homology classes of loops in {lean}`Y` are elements of {lean}`(ofHomeomorph e).H`. -/
@[expose]
def ofHomeomorph (e : Circle × Circle ≃ₜ Y) : FramedBoundaryTorus where
  torus := ⟨Y, ⟨e.symm.trans circleProdHomeomorphUnitAddTorus⟩⟩
  basis := .ofEquivFun (circleProdFirstHomologyEquiv e)

variable (e : Circle × Circle ≃ₜ Y)

/-- The homology class of the $`(p, q)` curve $`t \mapsto e(\exp(2\pi i p t), \exp(2\pi i q t))` on
the torus framed by {lean}`e`: the image under {lean}`e` of the class {lean}`TauCeti.torusClass p q`
of the $`(p, q)` curve of $`S^1 \times S^1`. -/
def torusCurveClass (p q : ℤ) : (ofHomeomorph e).H :=
  singularHomologyMap ℤ 1 e.toContinuousMap (torusClass p q)

/-- The class of the $`(p, q)` curve on the torus framed by {lean}`e` is the image under {lean}`e`
of the class of the $`(p, q)` curve of $`S^1 \times S^1`. -/
theorem torusCurveClass_eq_singularHomologyMap (p q : ℤ) :
    torusCurveClass e p q = singularHomologyMap ℤ 1 e.toContinuousMap (torusClass p q) :=
  (rfl)

/-- The class of the $`(p, q)` curve is its Hurewicz class in $`H_1(Y; \mathbb{Z})`. -/
theorem torusCurveClass_def (p q : ℤ) :
    torusCurveClass e p q =
      H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ ((torusCurve p q).map e.continuous)) :=
  singularHomologyMap_torusClass e.toContinuousMap p q

/-- *The coordinates of the $`(p, q)` curve.* For the torus framed by a parametrization {lean}`e`,
the homology class of the curve $`t \mapsto e(\exp(2\pi i p t), \exp(2\pi i q t))` has
$`(\mu, \lambda)`-coordinates $`(p, q)`. -/
@[simp]
theorem coord_torusCurveClass (p q : ℤ) :
    (ofHomeomorph e).coord (torusCurveClass e p q) = (p, q) := by
  have hE : (ofHomeomorph e).basis.equivFun (torusCurveClass e p q) = ![p, q] :=
    (congrArg (· (torusCurveClass e p q))
      (Module.Basis.equivFun_ofEquivFun (circleProdFirstHomologyEquiv e))).trans
      (circleProdFirstHomologyEquiv_singularHomologyMap_torusClass e p q)
  rw [← LinearEquiv.eq_symm_apply, coord_symm_apply]
  apply (ofHomeomorph e).basis.equivFun.injective
  rw [hE]
  ext i
  fin_cases i <;> simp

/-- The meridian class of the torus framed by {lean}`e` is the class of the first coordinate circle
$`t \mapsto e(\exp(2\pi i t), 1)`. -/
theorem ofHomeomorph_basis_zero : (ofHomeomorph e).basis 0 = torusCurveClass e 1 0 := by
  apply (ofHomeomorph e).coord.injective
  rw [coord_basis_zero, coord_torusCurveClass]

/-- The longitude class of the torus framed by {lean}`e` is the class of the second coordinate
circle $`t \mapsto e(1, \exp(2\pi i t))`. -/
theorem ofHomeomorph_basis_one : (ofHomeomorph e).basis 1 = torusCurveClass e 0 1 := by
  apply (ofHomeomorph e).coord.injective
  rw [coord_basis_one, coord_torusCurveClass]

/-- The class of the $`(p, q)` curve on the torus framed by {lean}`e` is primitive exactly when
{lean}`p` and {lean}`q` are coprime. -/
@[simp]
theorem isPrimitive_torusCurveClass_iff (p q : ℤ) :
    IsPrimitive (torusCurveClass e p q) ↔ IsCoprime p q := by
  rw [← (ofHomeomorph e).coord.isPrimitive_iff, coord_torusCurveClass, isPrimitive_prod_iff]

/-- *The $`(p, q)` curve has slope $`p / q`.* For coprime {lean}`p` and {lean}`q`, the slope of the
class of the curve $`t \mapsto e(\exp(2\pi i p t), \exp(2\pi i q t))` on the torus framed by
{lean}`e` has value $`p / q`, read as $`\infty` when $`q = 0`. -/
theorem value_mk_torusCurveClass {p q : ℤ} (hpq : IsCoprime p q) :
    (ofHomeomorph e).value
        (Slope.mk _ ((isPrimitive_torusCurveClass_iff e p q).2 hpq)) = slopeValue (p, q) := by
  rw [value_mk, coord_torusCurveClass]

end FramedBoundaryTorus

namespace IsSolidTorusNeighborhood

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}

/-- The *boundary torus of a knot exterior, framed by a solid torus neighbourhood* {lean}`Φ` of the
knot: the frontier of the exterior, the complement of the image of the open solid torus, framed by
its parametrization {name}`TauCeti.IsSolidTorusNeighborhood.exteriorFrontierHomeomorph`, which sends
$`(w, z) \in S^1 \times S^1` to $`\Phi (w, z)`. Its meridian is the class of the boundary
$`t \mapsto \Phi(\exp(2\pi i t), 1)` of a disc fibre and its longitude the class of the push-off
$`t \mapsto \Phi(1, \exp(2\pi i t))` of the knot; the class of the curve
$`t \mapsto \Phi(\exp(2\pi i p t), \exp(2\pi i q t))` has coordinates $`(p, q)`
({name}`TauCeti.FramedBoundaryTorus.coord_torusCurveClass`). -/
abbrev framedBoundaryTorus (h : IsSolidTorusNeighborhood f Φ) : FramedBoundaryTorus :=
  .ofHomeomorph h.exteriorFrontierHomeomorph

end IsSolidTorusNeighborhood

end TauCeti
