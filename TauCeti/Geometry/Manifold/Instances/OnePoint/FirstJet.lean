/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# First jets of Möbius transformations

Let $`\mathbb{k}` be a proper nontrivially normed field, such as $`\mathbb{C}`. The projective line
{forward_lean}`OnePoint 𝕜` is a one-dimensional manifold over $`\mathbb{k}`, with the affine chart
at finite points and the inverted chart $`w = 1 / z` at $`\infty`, so each tangent space is
$`\mathbb{k}` read in the preferred chart at that point.

This file computes the derivatives of Möbius transformations in these charts and shows that a
Möbius transformation is determined by its first jet at $`0` together with its value at $`\infty`.

* At a finite point $`z` with finite image, the derivative of $`z \mapsto (a z + b) / (c z + d)` is
  multiplication by $`(a d - b c) / (c z + d)^2`
  ({forward}`Matrix.GeneralLinearGroup.mfderiv_smul_coe`). Near $`z` the transformation, read in the
  affine charts, is this rational function
  ({forward}`Matrix.GeneralLinearGroup.writtenInExtChartAt_smul_coe_eventuallyEq`), with that
  derivative ({forward}`Matrix.GeneralLinearGroup.hasDerivAt_writtenInExtChartAt_smul_coe`).
* The subgroup of $`\operatorname{PGL}(2, \mathbb{k})` fixing $`0` and $`\infty` is the group
  $`\mathbb{k}^x` of dilations ({name}`OnePoint.pglFixingZeroInftyEquiv`), and this coordinate is
  the first jet at $`0`: an element fixing $`0` and $`\infty` has derivative $`a` at $`0`, where
  $`a` is its coordinate ({forward}`OnePoint.mfderiv_smul_zero_eq_pglFixingZeroInftyEquiv`). Read in
  the inverted chart at the other fixed point $`\infty`, its derivative is $`a^{-1}`
  ({forward}`OnePoint.mfderiv_smul_infty_eq_pglFixingZeroInftyEquiv`).
* *First-jet coordinates.* For distinct points $`p` and $`q` and a nonzero tangent vector $`v` at
  $`p`, exactly one element of $`\operatorname{PGL}(2, \mathbb{k})` sends $`0` to $`p` and $`\infty`
  to $`q` and has derivative $`v` at $`0` on the unit tangent vector $`1`
  ({forward}`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`). So
  $`g \mapsto (g \cdot 0, dg_0 1, g \cdot \infty)` identifies $`\operatorname{PGL}(2, \mathbb{k})`
  with the triples of a point, a nonzero tangent vector at it and a second point. This is the
  analogue, with one point replaced by a tangent direction, of the parametrization of
  $`\operatorname{PGL}(2, \mathbb{k})` by ordered triples of distinct points
  ({name}`OnePoint.existsUnique_pgl_smul_zero_one_infty_eq`). The derivative is taken in the
  preferred chart at $`g \cdot 0`, the affine chart when $`p` is finite and the inverted chart when
  $`p = \infty`.
* *Derivatives in charts.* The derivative {name}`mfderiv` on the tangent vector $`1` is the
  derivative of the local expression {name}`writtenInExtChartAt`, so the latter never vanishes
  ({forward}`OnePoint.deriv_writtenInExtChartAt_pgl_smul_ne_zero`). When $`g \cdot z_0 = p` is
  finite and nonzero at a finite point $`z_0`, both the affine chart and the inverted chart apply at
  $`p`. Read in the inverted chart, the local expression of $`g` at $`z_0` is the reciprocal of the
  affine one ({name}`OnePoint.invChart_eq_inv_writtenInExtChartAt_coe`), so its derivative $`v` at
  $`z_0` becomes $`-v / p^2` ({forward}`OnePoint.deriv_invChart_pgl_smul_coe`).

For the Riemann sphere, where $`\operatorname{PGL}(2, \mathbb{C})` is the group of automorphisms,
these coordinates normalize the reparametrizations of a genus-zero domain carrying two marked points
and a tangent direction at one of them, in the way that ordered triples normalize three marked
points.

## Main results

* {forward}`Matrix.GeneralLinearGroup.mfderiv_smul_coe`: the derivative of a Möbius transformation
  at a finite point with finite image.
* {forward}`OnePoint.mfderiv_pglFixingZeroInftyEquiv_symm_zero` and
  {forward}`OnePoint.mfderiv_pglFixingZeroInftyEquiv_symm_infty`: the dilation $`z \mapsto a z` has
  derivative $`a` at $`0` and $`a^{-1}` at $`\infty`.
* {forward}`OnePoint.mfderiv_pgl_smul_ne_zero`: the derivative of a Möbius transformation is nonzero
  on nonzero tangent vectors.
* {forward}`OnePoint.mfderiv_smul_zero_eq_pglFixingZeroInftyEquiv`: the coordinate of an element
  fixing $`0` and $`\infty` is its derivative at $`0`.
* {forward}`OnePoint.mfderiv_mul_pglFixingZeroInftyEquiv_symm_zero`: precomposing with the dilation
  $`z \mapsto a z` multiplies the derivative at $`0` by $`a`.
* {forward}`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`: the first-jet coordinates of
  $`\operatorname{PGL}(2, \mathbb{k})`.
* {forward}`OnePoint.deriv_writtenInExtChartAt_pgl_smul_ne_zero`: the derivative of a Möbius
  transformation read in the preferred charts is nonzero.
* {forward}`OnePoint.deriv_invChart_pgl_smul_coe`: the change of the first derivative from the
  affine to the inverted chart at the target.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81,
  Springer, 1981, §§1–2.
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91,
  Springer, 1983, §§3.2 and 4.3.
-/

public section

open Filter Matrix MulAction Set Topology

open scoped Manifold MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- A Möbius transformation of $`\operatorname{PGL}(2, \mathbb{k})` is differentiable. -/
private theorem mdifferentiableAt_pgl_smul (g : PGL(2, 𝕜)) (x : OnePoint 𝕜) :
    MDifferentiableAt 𝓘(𝕜) 𝓘(𝕜) (fun y : OnePoint 𝕜 ↦ g • y) x :=
  (contMDiff_const_smul (I := 𝓘(𝕜)) (n := ⊤) g).mdifferentiable (by simp) x

/-- The derivative of a Möbius transformation of $`\operatorname{PGL}(2, \mathbb{k})` vanishes on no
nonzero tangent vector, since the transformation is a diffeomorphism. -/
theorem mfderiv_pgl_smul_ne_zero (g : PGL(2, 𝕜)) (x : OnePoint 𝕜) {v : 𝕜} (hv : v ≠ 0) :
    (mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun y : OnePoint 𝕜 ↦ g • y) x v : 𝕜) ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := (Diffeomorph.constSmul 𝓘(𝕜) ⊤ g).isInvertible_mfderiv (x := x) (by simp)
  rw [Diffeomorph.coe_constSmul] at he
  rw [← he] at h
  exact hv (e.map_eq_zero_iff.1 h)

end OnePoint

namespace Matrix.GeneralLinearGroup

open OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- Near a finite point {lean}`z` that is not a pole, a Möbius transformation read in the affine
charts at {lean}`z` and at its image is $`w \mapsto (a w + b) / (c w + d)`. -/
theorem writtenInExtChartAt_smul_coe_eventuallyEq (g : GL (Fin 2) 𝕜) {z : 𝕜}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) (fun x ↦ g • x) =ᶠ[𝓝 z]
      fun w ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
  have hq : Continuous fun w : 𝕜 ↦ g 1 0 * w + g 1 1 := by fun_prop
  have hgz : g • (z : OnePoint 𝕜) = (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : 𝕜) :
      OnePoint 𝕜) := by
    rw [smul_some_eq_ite, ite_eq_right_iff.2 fun h ↦ absurd h hz]
  filter_upwards [hq.continuousAt.eventually_ne hz] with w hw
  simp [writtenInExtChartAt, hgz, smul_some_eq_ite, hw]

/-- At a finite point {lean}`z` that is not a pole, $`z \mapsto (a z + b) / (c z + d)`, read in the
affine charts at {lean}`z` and at its image, has derivative $`(a d - b c) / (c z + d)^2`. -/
theorem hasDerivAt_writtenInExtChartAt_smul_coe (g : GL (Fin 2) 𝕜) {z : 𝕜}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    HasDerivAt (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) fun x ↦ g • x)
      ((g : Matrix (Fin 2) (Fin 2) 𝕜).det / (g 1 0 * z + g 1 1) ^ 2) z :=
  ((TauCeti.hasDerivAt_mul_add_div_mul_add hz).congr_of_eventuallyEq
    (writtenInExtChartAt_smul_coe_eventuallyEq g hz)).congr_deriv (by rw [det_fin_two])

/-- *The derivative of a Möbius transformation.* At a finite point {lean}`z` that is not a pole,
$`z \mapsto (a z + b) / (c z + d)` has derivative $`(a d - b c) / (c z + d)^2`, read in the affine
charts at {lean}`z` and at its image. -/
theorem mfderiv_smul_coe (g : GL (Fin 2) 𝕜) {z : 𝕜} (hz : g 1 0 * z + g 1 1 ≠ 0) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ g • x) z v =
      ((g : Matrix (Fin 2) (Fin 2) 𝕜).det / (g 1 0 * z + g 1 1) ^ 2 * v : 𝕜) := by
  refine ((contMDiff_const_smul (I := 𝓘(𝕜)) (n := ⊤) g).continuous.continuousAt
    |>.mfderiv_apply_eq_of_hasDerivWithinAt EventuallyEq.rfl ?_ v).trans (mul_comm v _)
  simpa using hasDerivAt_writtenInExtChartAt_smul_coe g hz

end Matrix.GeneralLinearGroup

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- *The dilation $`z \mapsto a z` has derivative {lean}`a` at $`0`.* -/
theorem mfderiv_pglFixingZeroInftyEquiv_symm_zero (a : 𝕜ˣ) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜)) • x)
      ((0 : 𝕜) : OnePoint 𝕜) v = (a * v : 𝕜) := by
  refine ((mdifferentiableAt_pgl_smul _ _).continuousAt.mfderiv_apply_eq_of_hasDerivWithinAt
    (Eventually.of_forall fun w ↦ ?_) (φ := fun w : 𝕜 ↦ (a : 𝕜) * w)
    (((hasDerivAt_id _).const_mul (a : 𝕜)).congr_deriv (mul_one _)).hasDerivWithinAt v).trans
    (mul_comm v _)
  simp [writtenInExtChartAt]

/-- *The dilation $`z \mapsto a z` has derivative $`a^{-1}` at $`\infty`*, read in the inverted
chart, in which it is $`w \mapsto a^{-1} w`. -/
theorem mfderiv_pglFixingZeroInftyEquiv_symm_infty (a : 𝕜ˣ) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜)) • x)
      (∞ : OnePoint 𝕜) v = (((a⁻¹ : 𝕜ˣ) : 𝕜) * v : 𝕜) := by
  refine ((mdifferentiableAt_pgl_smul _ _).continuousAt.mfderiv_apply_eq_of_hasDerivWithinAt
    (Eventually.of_forall fun w ↦ ?_) (φ := fun w : 𝕜 ↦ ((a⁻¹ : 𝕜ˣ) : 𝕜) * w)
    (((hasDerivAt_id _).const_mul ((a⁻¹ : 𝕜ˣ) : 𝕜)).congr_deriv (mul_one _)).hasDerivWithinAt
    v).trans (mul_comm v _)
  simp only [writtenInExtChartAt, extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply]
  rw [pglFixingZeroInftyEquiv_symm_smul_infty, chartAt_infty]
  by_cases hw : w = 0
  · simp [hw]
  · simp [hw, mul_comm]

/-- *The coordinate of an element fixing $`0` and $`\infty` is its first jet at $`0`*: the unit $`a`
attached to it by {name}`OnePoint.pglFixingZeroInftyEquiv` is its derivative at $`0`. -/
@[simp]
theorem mfderiv_smul_zero_eq_pglFixingZeroInftyEquiv
    (g : fixingSubgroup PGL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜)}) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ (g : PGL(2, 𝕜)) • x) ((0 : 𝕜) : OnePoint 𝕜) v =
      ((pglFixingZeroInftyEquiv g : 𝕜) * v : 𝕜) := by
  conv_lhs => rw [← pglFixingZeroInftyEquiv.symm_apply_apply g]
  exact mfderiv_pglFixingZeroInftyEquiv_symm_zero _ v

/-- The derivative at $`\infty` of an element fixing $`0` and $`\infty`, read in the inverted chart,
is the inverse of its derivative at $`0`. -/
@[simp]
theorem mfderiv_smul_infty_eq_pglFixingZeroInftyEquiv
    (g : fixingSubgroup PGL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜)}) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ (g : PGL(2, 𝕜)) • x) (∞ : OnePoint 𝕜) v =
      ((((pglFixingZeroInftyEquiv g)⁻¹ : 𝕜ˣ) : 𝕜) * v : 𝕜) := by
  conv_lhs => rw [← pglFixingZeroInftyEquiv.symm_apply_apply g]
  exact mfderiv_pglFixingZeroInftyEquiv_symm_infty _ v

/-- Precomposing a Möbius transformation with the dilation $`z \mapsto a z` multiplies its
derivative at $`0` by {lean}`a`. -/
theorem mfderiv_mul_pglFixingZeroInftyEquiv_symm_zero (g : PGL(2, 𝕜)) (a : 𝕜ˣ) (v : 𝕜) :
    mfderiv 𝓘(𝕜) 𝓘(𝕜)
      (fun x : OnePoint 𝕜 ↦ (g * (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜))) • x)
      ((0 : 𝕜) : OnePoint 𝕜) v =
      (a : 𝕜) • mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ g • x) ((0 : 𝕜) : OnePoint 𝕜) v := by
  have hcomp : (fun x : OnePoint 𝕜 ↦ (g * (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜))) • x) =
      (fun x ↦ g • x) ∘ fun x ↦ (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜)) • x :=
    funext fun x ↦ mul_smul _ _ x
  rw [mfderiv_congr hcomp]
  -- The dilation fixes `0`, so the chain rule evaluates the derivative of `g` at `0` itself.
  refine (mfderiv_comp_apply_of_eq ((0 : 𝕜) : OnePoint 𝕜) (y := ((0 : 𝕜) : OnePoint 𝕜))
    (mdifferentiableAt_pgl_smul _ _) (mdifferentiableAt_pgl_smul _ _) (by simp) v).trans ?_
  rw [mfderiv_pglFixingZeroInftyEquiv_symm_zero]
  exact (mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ g • x) _).map_smul (a : 𝕜) v

/-- *First-jet coordinates of $`\operatorname{PGL}(2, \mathbb{k})`.* For distinct points {lean}`p`
and {lean}`q` of the projective line and a nonzero tangent vector {lean}`v` at {lean}`p`, read in
the preferred chart at {lean}`p`, exactly one Möbius transformation sends $`0` to {lean}`p` and
$`\infty` to {lean}`q` and has derivative {lean}`v` at $`0` on the tangent vector $`1`. -/
theorem existsUnique_pgl_smul_zero_infty_mfderiv_eq {p q : OnePoint 𝕜} (hpq : p ≠ q) {v : 𝕜}
    (hv : v ≠ 0) :
    ∃! g : PGL(2, 𝕜), g • ((0 : 𝕜) : OnePoint 𝕜) = p ∧ g • (∞ : OnePoint 𝕜) = q ∧
      mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ g • x) ((0 : 𝕜) : OnePoint 𝕜) (1 : 𝕜) = v := by
  classical
  -- Some transformation sends `0` to `p` and `∞` to `q`; correct its derivative by a dilation.
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p, q} : Finset (OnePoint 𝕜))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨h, h0, -, hinf⟩ :=
    (existsUnique_pgl_smul_zero_one_infty_eq (Ne.symm hr.1) hpq hr.2).exists
  set u : 𝕜 := mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun x : OnePoint 𝕜 ↦ h • x) ((0 : 𝕜) : OnePoint 𝕜) (1 : 𝕜)
  have hu : u ≠ 0 := mfderiv_pgl_smul_ne_zero h _ one_ne_zero
  -- Two transformations agreeing at `0` and `∞` differ by a dilation.
  have hfix (g : PGL(2, 𝕜)) (hg0 : g • ((0 : 𝕜) : OnePoint 𝕜) = p)
      (hginf : g • (∞ : OnePoint 𝕜) = q) :
      ∃ a : 𝕜ˣ, g = h * (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜)) := by
    have hmem : h⁻¹ * g ∈
        fixingSubgroup PGL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜)} := by
      simp [mem_fixingSubgroup_iff, mul_smul, hg0, hginf, ← h0, ← hinf]
    refine ⟨pglFixingZeroInftyEquiv ⟨_, hmem⟩, ?_⟩
    rw [pglFixingZeroInftyEquiv.symm_apply_apply, mul_inv_cancel_left]
  refine ⟨h * (pglFixingZeroInftyEquiv.symm (Units.mk0 (v / u) (div_ne_zero hv hu)) :
    PGL(2, 𝕜)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [mul_smul, h0]
  · rw [mul_smul, pglFixingZeroInftyEquiv_symm_smul_infty, hinf]
  · rw [mfderiv_mul_pglFixingZeroInftyEquiv_symm_zero]
    exact div_mul_cancel₀ v hu
  · rintro g ⟨hg0, hginf, hgv⟩
    obtain ⟨a, rfl⟩ := hfix g hg0 hginf
    rw [mfderiv_mul_pglFixingZeroInftyEquiv_symm_zero] at hgv
    have ha : a = Units.mk0 (v / u) (div_ne_zero hv hu) := Units.ext (eq_div_of_mul_eq hu hgv)
    rw [ha]

/-! ### Derivatives in charts and the inverted chart at the target -/

/-- The derivative of a Möbius transformation, read in the preferred charts, is nonzero. -/
theorem deriv_writtenInExtChartAt_pgl_smul_ne_zero (g : PGL(2, 𝕜)) (x : OnePoint 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ g • y) (extChartAt 𝓘(𝕜) x x) ≠ 0 := by
  rw [← (mdifferentiableAt_pgl_smul g x).mfderiv_apply_one_eq_deriv_writtenInExtChartAt]
  exact mfderiv_pgl_smul_ne_zero g x one_ne_zero

/-- The derivative at a finite point {lean}`z` of a Möbius transformation, read in the affine chart
at {lean}`z` and the preferred chart at its image, is nonzero. -/
theorem deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero (g : PGL(2, 𝕜)) (z : 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) fun y ↦ g • y) z ≠ 0 := by
  have h : extChartAt 𝓘(𝕜) (z : OnePoint 𝕜) (z : OnePoint 𝕜) = z := by simp
  simpa only [h] using deriv_writtenInExtChartAt_pgl_smul_ne_zero g (z : OnePoint 𝕜)

/-- *First jets in the inverted chart.* When $`g \cdot z_0 = p` is finite and nonzero, reading
{lean}`g` in the inverted chart at {lean}`p` instead of the affine chart changes its derivative at
{lean}`z₀` from $`v` to $`-v / p^2`. -/
theorem deriv_invChart_pgl_smul_coe {g : PGL(2, 𝕜)} {z₀ p : 𝕜} (hp0 : p ≠ 0)
    (hp : g • (z₀ : OnePoint 𝕜) = p) :
    deriv (fun z : 𝕜 ↦ invChart (g • (z : OnePoint 𝕜))) z₀ =
      -deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) fun y ↦ g • y) z₀ / p ^ 2 := by
  have h0 : writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) (fun y ↦ g • y) z₀ = p :=
    writtenInExtChartAt_coe_self_of_eq_coe hp
  have hd := (differentiableAt_of_deriv_ne_zero
    (deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g z₀)).hasDerivAt.inv (by rwa [h0])
  have hfun : (fun z : 𝕜 ↦ invChart (g • (z : OnePoint 𝕜))) =
      (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) fun y ↦ g • y)⁻¹ :=
    funext (invChart_eq_inv_writtenInExtChartAt_coe (f := fun y ↦ g • y) (hp ▸ coe_ne_infty p))
  rw [hfun, ← h0]
  exact hd.deriv

end OnePoint
