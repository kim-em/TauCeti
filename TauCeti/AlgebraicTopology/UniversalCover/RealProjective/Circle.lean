/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Geometry.Sphere.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The real projective line is homeomorphic to the circle

For $`n = 1`, real projective space $`\mathrm{RP}^1` is homeomorphic to the complex unit circle
{name}`Circle` via the map sending the antipodal class of a unit vector
$`(x_0, x_1) \in S^1 \subseteq \mathbb{R}^2`, identified with $`z = x_0 + i x_1`, to $`z^2` in
{name}`Circle`. The map is well-defined because $`(-z)^2 = z^2`, and is a continuous bijection from
a compact space to a Hausdorff space, hence a homeomorphism. It is used to compute
$`\pi_1(\mathrm{RP}^1)` in
{module -checked}`TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Line`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.Line.toCircle`: the squared complex coordinate on
  $`\mathrm{RP}^1`.
* {forward}`TauCeti.RealProjectiveSpace.Line.toCircle_apply_mk`: evaluation of
  {forward (full := TauCeti.RealProjectiveSpace.Line.toCircle)}`toCircle` on a unit vector.
* {forward}`TauCeti.RealProjectiveSpace.Line.homeomorphCircle`: the homeomorphism
  $`\mathrm{RP}^1 \simeq_{t} \operatorname{Circle}`.
* {forward}`TauCeti.RealProjectiveSpace.Line.homeomorphCircle_apply`: forward evaluation of
  {forward (full := TauCeti.RealProjectiveSpace.Line.homeomorphCircle)}`homeomorphCircle`.
* {forward}`TauCeti.RealProjectiveSpace.Line.homeomorphCircle_symm_apply`: backward evaluation of
  {forward (full := TauCeti.RealProjectiveSpace.Line.homeomorphCircle)}`homeomorphCircle`.
* {forward}`TauCeti.RealProjectiveSpace.Line.basepoint`: the natural basepoint of $`\mathrm{RP}^1`
  corresponding to {lean}`1 : Circle`.
* {forward}`TauCeti.RealProjectiveSpace.Line.toCircle_basepoint`:
  {forward (full := TauCeti.RealProjectiveSpace.Line.toCircle)}`toCircle` sends
  {forward (full := TauCeti.RealProjectiveSpace.Line.basepoint)}`basepoint` to $`1`.
* {forward}`Projectivization.lineHomeomorphCircle`: the projective line
  $`\mathbb{P}(\mathbb{R}, \operatorname{Fin}(2) \to \mathbb{R})` as the circle,
  $`[x : y] \mapsto (x + i y)^2 / (x^2 + y^2)`.
-/

public section

namespace TauCeti

open Metric
open scoped _root_.EuclideanSpace Real

namespace RealProjectiveSpace

namespace Line

noncomputable section

/-- The map from $`\mathrm{RP}^1` to the complex circle induced by squaring a unit-vector
representative. Squaring makes the value independent of the choice between the two antipodal
representatives. -/
def toCircle : RealProjectiveSpace 1 → Circle :=
  RealProjectiveSpace.lift 1 (fun x => EuclideanSpace.sphereHomeomorphCircle x ^ 2) fun x => by
    rw [EuclideanSpace.sphereHomeomorphCircle_neg]
    exact neg_sq _

/-- On a unit-vector representative, {name}`toCircle` is the square of its complex coordinate. -/
@[simp]
lemma toCircle_apply_mk (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    toCircle (mk 1 x) = EuclideanSpace.sphereHomeomorphCircle x ^ 2 :=
  RealProjectiveSpace.lift_mk 1 _ _ x

/-- The squared-coordinate map from $`\mathrm{RP}^1` to the complex circle is continuous. -/
private lemma continuous_toCircle : Continuous toCircle :=
  (isQuotientMap_mk 1).continuous_iff.mpr
    ((EuclideanSpace.sphereHomeomorphCircle.continuous.pow 2).congr
      fun x => (toCircle_apply_mk x).symm)

/-- The squared-coordinate map from $`\mathrm{RP}^1` to the complex circle is injective. -/
private lemma injective_toCircle : Function.Injective toCircle := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := mk_surjective 1 x
  obtain ⟨y, rfl⟩ := mk_surjective 1 y
  rw [toCircle_apply_mk, toCircle_apply_mk] at hxy
  have hxy' : (EuclideanSpace.sphereHomeomorphCircle x : ℂ) ^ 2 =
      (EuclideanSpace.sphereHomeomorphCircle y : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, hxy]
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp hxy'
  · exact congrArg (mk 1) (EuclideanSpace.sphereHomeomorphCircle.injective <| Circle.ext h)
  · rw [mk_eq_mk_iff]
    refine Or.inr <| EuclideanSpace.sphereHomeomorphCircle.injective ?_
    rw [EuclideanSpace.sphereHomeomorphCircle_neg]
    exact Circle.ext h

/-- The squared-coordinate map from $`\mathrm{RP}^1` to the complex circle is surjective. -/
private lemma surjective_toCircle : Function.Surjective toCircle := by
  intro z
  obtain ⟨w, hw⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective z
  refine ⟨mk 1 (EuclideanSpace.sphereHomeomorphCircle.symm w), ?_⟩
  rw [toCircle_apply_mk, EuclideanSpace.sphereHomeomorphCircle.apply_symm_apply]
  exact hw

/-- The squared-coordinate map from $`\mathrm{RP}^1` to the complex circle is bijective. -/
private lemma bijective_toCircle : Function.Bijective toCircle :=
  ⟨injective_toCircle, surjective_toCircle⟩

/-- *The real projective line is homeomorphic to the circle.* The map sends the antipodal class
of a unit vector, viewed as a complex number $`z`, to $`z^2`. -/
def homeomorphCircle : RealProjectiveSpace 1 ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toCircle bijective_toCircle)
    continuous_toCircle

/-- The homeomorphism $`\mathrm{RP}^1 \simeq_{t} \operatorname{Circle}` evaluates as the
squared-coordinate map. -/
@[simp]
lemma homeomorphCircle_apply (x : RealProjectiveSpace 1) :
    homeomorphCircle x = toCircle x :=
  congrArg (fun e : RealProjectiveSpace 1 ≃ Circle => e x)
    (Continuous.toEquiv_homeoOfEquivCompactToT2 continuous_toCircle)

/-- The inverse homeomorphism $`\operatorname{Circle} \simeq_{t} \mathrm{RP}^1` evaluates on squares
of unit vectors. -/
@[simp]
lemma homeomorphCircle_symm_apply (w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    homeomorphCircle.symm (EuclideanSpace.sphereHomeomorphCircle w ^ 2) = mk 1 w := by
  rw [Homeomorph.symm_apply_eq, homeomorphCircle_apply, toCircle_apply_mk]

/-- A natural basepoint of $`\mathrm{RP}^1`: the antipodal class of the Euclidean unit vector
corresponding to $`1 : \mathbb{C}` under
{name (full := TauCeti.EuclideanSpace.sphereHomeomorphCircle)}`sphereHomeomorphCircle`. -/
def basepoint : RealProjectiveSpace 1 :=
  mk 1 (EuclideanSpace.sphereHomeomorphCircle.symm 1)

/-- The squared-coordinate map on $`\mathrm{RP}^1` sends the natural basepoint to
{lean}`1 : Circle`. -/
@[simp]
lemma toCircle_basepoint : toCircle basepoint = 1 := by
  simp [basepoint]

end
end Line
end RealProjectiveSpace
end TauCeti

namespace Projectivization

open TauCeti
open scoped LinearAlgebra.Projectivization

noncomputable section

/-- The projective line {lean}`ℙ ℝ (Fin 2 → ℝ)` is homeomorphic to the circle, by
$`[x : y] \mapsto ((x + i y) / \|(x, y)\|)^2`: the homeomorphism
{name}`TauCeti.RealProjectiveSpace.Line.homeomorphCircle` read in homogeneous coordinates. -/
def lineHomeomorphCircle : ℙ ℝ (Fin 2 → ℝ) ≃ₜ Circle :=
  (RealProjectiveSpace.homeomorphProjectivization 1).symm.trans
    RealProjectiveSpace.Line.homeomorphCircle

/-- The homeomorphism of the projective line with the circle in homogeneous coordinates:
$`[x : y] \mapsto (x + i y)^2 / (x^2 + y^2)`. -/
@[simp]
theorem coe_lineHomeomorphCircle_mk (w : Fin 2 → ℝ) (hw : w ≠ 0) :
    (lineHomeomorphCircle (mk ℝ w hw) : ℂ) =
      (w 0 + w 1 * Complex.I) ^ 2 / (w 0 ^ 2 + w 1 ^ 2 : ℝ) := by
  have hn : ‖WithLp.toLp 2 w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [lineHomeomorphCircle, Homeomorph.trans_apply,
    RealProjectiveSpace.homeomorphProjectivization_symm_mk_eq_normalize,
    RealProjectiveSpace.Line.homeomorphCircle_apply, RealProjectiveSpace.Line.toCircle_apply_mk,
    Circle.coe_pow, EuclideanSpace.coe_sphereHomeomorphCircle_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← hn]
  push_cast
  field_simp

end

end Projectivization
