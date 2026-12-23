/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal endpoints of a geodesic line

The geodesic line {forward_lean (ns := TauCeti.UpperHalfPlane)}`geodesicLine g` is the
$`g`-translate of the upward imaginary axis, which runs from the boundary point $`0` to the boundary
point $`\infty`. Its ideal endpoints are therefore $`g \cdot 0` (backward) and $`g \cdot \infty`
(forward), for the action of $`\operatorname{PSL}(2, \mathbb{R})` on {lean}`OnePoint ℝ`
({name}`OnePoint.instMulActionPSL`). This file describes the arc of ideal points on each side of a
geodesic line, and determines from the endpoints the side form
{forward_lean (ns := TauCeti.UpperHalfPlane)}`sideForm g` of
{module}`TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane`, whose sign on $`\mathbb{H}` is the side
of the line. The open arc of ideal points to the left of the line,
$`\operatorname{boundaryLeftHalfPlane}(g) = g \cdot \{x \in \mathbb{R} \mid x < 0\}`, is described
on its finite part by the same form
({forward (full := TauCeti.UpperHalfPlane.coe_mem_boundaryLeftHalfPlane_iff)}`coe_mem_boundaryLeftHalfPlane_iff`).

In terms of the endpoints: a geodesic line from $`\infty` down to the real point $`e` has
$`\operatorname{sideForm}(g, z) = e - \operatorname{Re} z`
({forward (full := TauCeti.UpperHalfPlane.sideForm_eq_of_smul_zero_eq_infty)}`sideForm_eq_of_smul_zero_eq_infty`),
one from $`e` up to $`\infty` has $`\operatorname{sideForm}(g, z) = \operatorname{Re} z - e`
({forward (full := TauCeti.UpperHalfPlane.sideForm_eq_of_smul_infty_eq_infty)}`sideForm_eq_of_smul_infty_eq_infty`),
and one between two real points $`e_0` and $`e_1` is the semicircle on the diameter $`[e_0, e_1]`,
with {forward_lean (ns := TauCeti.UpperHalfPlane)}`sideForm g` a positive multiple of
$`(e_1 - e_0)(\rho^2 - |z - m|^2)` for the midpoint $`m` and the half-length $`\rho`
({forward (full := TauCeti.UpperHalfPlane.exists_sideForm_eq_of_smul_zero_of_smul_infty)}`exists_sideForm_eq_of_smul_zero_of_smul_infty`);
its left side contains $`\infty` exactly when $`e_0 < e_1`
({forward (full := TauCeti.UpperHalfPlane.infty_mem_boundaryLeftHalfPlane_iff)}`infty_mem_boundaryLeftHalfPlane_iff`).

Finally, the endpoints determine the oriented geodesic up to reparametrisation: two elements with
the same backward and forward endpoints differ by a dilation on the right
({forward (full := TauCeti.UpperHalfPlane.exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq)}`exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq`);
in particular a geodesic line ending at $`\infty` is that of a translation
({forward (full := TauCeti.UpperHalfPlane.exists_eq_upperRightHom_mul_dilation)}`exists_eq_upperRightHom_mul_dilation`).
An element is determined by the point at parameter $`0` and the forward endpoint
({forward (full := TauCeti.UpperHalfPlane.eq_of_geodesicLine_zero_eq_of_smul_infty_eq)}`eq_of_geodesicLine_zero_eq_of_smul_infty_eq`).
Dually, an element fixing both endpoints of a geodesic line is a conjugate of a dilation,
translating along that line
({forward (full := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_smul_eq_self)}`exists_eq_conj_dilation_of_smul_eq_self`).
Every hyperbolic element, the class of a matrix whose trace has absolute value greater than $`2`,
fixes two distinct ideal points
({name}`Matrix.ProjectiveSpecialLinearGroup.exists_ne_smul_eq_self_of_two_lt_abs_trace`) and so is
of this form
({forward (full := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace)}`exists_eq_conj_dilation_of_two_lt_abs_trace`).
An element conjugating a nontrivial dilation to itself or to its inverse either is a dilation or
exchanges $`0` and $`\infty`
({forward (full := TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation)}`exists_eq_dilation_or_antidiag_of_conj_dilation`).

## Main declarations

* {forward}`TauCeti.UpperHalfPlane.sideForm_eq_of_smul_zero_eq_infty`,
  {forward (full := TauCeti.UpperHalfPlane.sideForm_eq_of_smul_infty_eq_infty)}`sideForm_eq_of_smul_infty_eq_infty`,
  {forward (full := TauCeti.UpperHalfPlane.exists_sideForm_eq_of_smul_zero_of_smul_infty)}`exists_sideForm_eq_of_smul_zero_of_smul_infty`:
  the side form of a geodesic line in terms of its endpoints.
* {forward_lean}`TauCeti.UpperHalfPlane.boundaryLeftHalfPlane g`: the open arc of ideal points to
  the left of {forward_lean (ns := TauCeti.UpperHalfPlane)}`geodesicLine g`, with
  {forward (full := TauCeti.UpperHalfPlane.coe_mem_boundaryLeftHalfPlane_iff)}`coe_mem_boundaryLeftHalfPlane_iff`
  and
  {forward (full := TauCeti.UpperHalfPlane.infty_mem_boundaryLeftHalfPlane_iff)}`infty_mem_boundaryLeftHalfPlane_iff`.
* {forward}`TauCeti.UpperHalfPlane.exists_geodesicLine_zero_eq_and_smul_infty_eq`: a geodesic line
  from any point of $`\mathbb{H}` to any ideal point.
* {forward}`TauCeti.UpperHalfPlane.dilation_smul_eq_self_iff`: a nontrivial dilation fixes exactly
  the ideal points $`0` and $`\infty`.
* {forward}`TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace`: the hyperbolic
  normal form, every hyperbolic element of $`\operatorname{PSL}(2, \mathbb{R})` is conjugate to a
  nontrivial dilation.
* {forward}`TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation`: an element
  normalizing the group generated by a nontrivial dilation is a dilation or exchanges $`0` and
  $`\infty`.
* {forward}`TauCeti.UpperHalfPlane.strictMono_re_geodesicLine`: along a semicircle from $`e_0` to
  $`e_1 > e_0`, the real part increases strictly, between $`e_0` and $`e_1`.
* {forward}`TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff_normSq_eq`: the geodesic line from the
  real point $`e_0` to the real point $`e_1` consists of the points $`z` with
  $`|z|^2 = (e_0 + e_1) \operatorname{Re} z - e_0 e_1`; along it the squared distance $`|z - c|^2`
  to a real point $`c` is an affine function of $`\operatorname{Re} z`
  ({forward (full := TauCeti.UpperHalfPlane.normSq_sub_eq_of_mem_range_geodesicLine)}`normSq_sub_eq_of_mem_range_geodesicLine`),
  and a point of the line is determined by its real part
  ({forward (full := TauCeti.UpperHalfPlane.injOn_re_range_geodesicLine)}`injOn_re_range_geodesicLine`).
* {forward}`UpperHalfPlane.toPoint_smul_infty`: the affine map
  {forward_lean (ns := UpperHalfPlane)}`toPoint A` fixes the ideal point $`\infty`.

## Source

Walkden, _Hyperbolic geometry_ (MATH32051 lecture notes, Manchester 2019), §4.1 (the action of a
Möbius transformation on $`\partial\mathbb{H}`, $`\gamma(\infty) = a/c`, $`\gamma(-d/c) = \infty`)
and §4.3 (geodesics are determined by their endpoints; Lemma 4.3.1, the semicircle with endpoints
$`\zeta_- < \zeta_+` is carried to the imaginary axis by $`z \mapsto (z - \zeta_+)/(z - \zeta_-)`);
Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and symbolic
coding of geodesics*, Clay Math. Proc. 10 (2010), Theorem 3.1 p. 10 (geodesics are semicircles and
vertical lines).
-/

public section

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty mk_smul_zero_eq_infty_iff mk_smul_infty_eq_infty_iff
  mk_smul_zero_eq_coe_iff mk_smul_infty_eq_coe_iff)
open Matrix.SpecialLinearGroup (dilation eq_dilation_two_mul_log)

/-! ### Dilations and {name}`pslS` on the ideal boundary -/

-- Not `@[simp]`: `OnePoint.pslMk_smul` rewrites the left-hand sides of these three lemmas, a
-- class of a matrix acting, into the `GL` action first.
/-- A dilation fixes the ideal point $`0`. -/
theorem dilation_smul_zero (s : ℝ) :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  simp [OnePoint.smul_some_eq_ite, Real.exp_ne_zero]

/-- A dilation fixes the ideal point $`\infty`. -/
theorem dilation_smul_infty (s : ℝ) :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
  simp [OnePoint.smul_infty_eq_self_iff]

/-- A dilation acts on the real ideal points as multiplication by $`\exp s`. -/
theorem dilation_smul_coe (s x : ℝ) :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • (x : OnePoint ℝ) =
      ((Real.exp s * x : ℝ) : OnePoint ℝ) := by
  have h : Real.exp (s / 2) * x / Real.exp (-(s / 2)) = Real.exp s * x := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_right_comm, ← Real.exp_add, add_halves]
  simp [OnePoint.smul_some_eq_ite, Real.exp_ne_zero, h]

/-- A nontrivial dilation fixes exactly the ideal points $`0` and $`\infty`. -/
theorem dilation_smul_eq_self_iff {s : ℝ} (hs : s ≠ 0) {η : OnePoint ℝ} :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • η = η ↔ η = ((0 : ℝ) : OnePoint ℝ) ∨ η = ∞ := by
  induction η using OnePoint.rec with
  | infty =>
    rw [dilation_smul_infty]
    simp
  | coe x =>
    have hs1 : Real.exp s - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hs (Real.exp_eq_one_iff s |>.1 h)
    rw [dilation_smul_coe, OnePoint.coe_eq_coe]
    simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    constructor
    · intro h
      have : (Real.exp s - 1) * x = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hs1
    · rintro rfl
      simp

/-- {name}`pslS`, the class of $`z \mapsto -1/z`, sends the ideal point $`0` to $`\infty`. -/
@[simp]
theorem pslS_smul_zero : pslS • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  simp [pslS_eq_mk, ModularGroup.coe_S]

/-- {name}`pslS`, the class of $`z \mapsto -1/z`, sends the ideal point $`\infty` to $`0`. -/
@[simp]
theorem pslS_smul_infty : pslS • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  simp [pslS_eq_mk, ModularGroup.coe_S, OnePoint.smul_infty_eq_ite]

/-- Conjugating a dilation by {name}`pslS` inverts it. -/
theorem pslS_mul_dilation_mul_pslS (s : ℝ) :
    pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * pslS =
      ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [pslS_eq_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ←
    Matrix.ProjectiveSpecialLinearGroup.mk_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, neg_div]

/-! ### The endpoints of a representative -/

/-! ### The ideal arc on the left of a geodesic line -/

/-- The open arc of ideal points to the left of {lean}`geodesicLine g`: the {lean}`g`-translate of
the negative real numbers. -/
def boundaryLeftHalfPlane (g : PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  g • (((↑) : ℝ → OnePoint ℝ) '' Set.Iio 0)

-- The body of `boundaryLeftHalfPlane` is not `@[expose]`d, so downstream modules rewrite with
-- this.
/-- Restatement of the body of {name}`boundaryLeftHalfPlane`, unfolded from the definition. -/
theorem boundaryLeftHalfPlane_def (g : PSL(2, ℝ)) :
    boundaryLeftHalfPlane g = g • (((↑) : ℝ → OnePoint ℝ) '' Set.Iio 0) := by
  rfl

/-- Translating the left ideal arc of {lean}`g` by {lean}`h` gives the left ideal arc of
$`h \cdot g`. -/
@[simp]
theorem smul_boundaryLeftHalfPlane (h g : PSL(2, ℝ)) :
    h • boundaryLeftHalfPlane g = boundaryLeftHalfPlane (h * g) := by
  rw [boundaryLeftHalfPlane, boundaryLeftHalfPlane, smul_smul]

/-- Reparametrising a geodesic line by a dilation does not change its left ideal arc. -/
@[simp]
theorem boundaryLeftHalfPlane_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) :
    boundaryLeftHalfPlane (g * ↑(dilation s)) = boundaryLeftHalfPlane g := by
  rw [boundaryLeftHalfPlane, boundaryLeftHalfPlane, ← smul_smul]
  congr 1
  rw [← Set.image_smul, Set.image_image]
  simp only [dilation_smul_coe]
  ext p
  simp only [Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mul_neg_of_pos_of_neg (Real.exp_pos s) hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Real.exp (-s) * x, mul_neg_of_pos_of_neg (Real.exp_pos _) hx, ?_⟩
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- A real ideal point lies on the left ideal arc of {lean}`g` exactly when the side form is
negative there. -/
theorem coe_mem_boundaryLeftHalfPlane_iff (g : PSL(2, ℝ)) (x : ℝ) :
    (x : OnePoint ℝ) ∈ boundaryLeftHalfPlane g ↔ sideForm g x < 0 := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [boundaryLeftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv,
    OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, sideForm_mk_ofReal]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, ← sub_eq_add_neg, neg_mul]
  by_cases h : -(A 1 0 * x) + A 0 0 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, Set.mem_image, OnePoint.coe_eq_coe, Set.mem_Iio, exists_eq_right]
    rw [div_neg_iff, mul_neg_iff]

/-- The backward endpoint of a geodesic line is not on its left ideal arc. -/
@[simp]
theorem smul_zero_notMem_boundaryLeftHalfPlane (g : PSL(2, ℝ)) :
    g • ((0 : ℝ) : OnePoint ℝ) ∉ boundaryLeftHalfPlane g := by
  rw [boundaryLeftHalfPlane, Set.smul_mem_smul_set_iff]
  rintro ⟨x, hx, hx₀⟩
  exact (Set.mem_Iio.1 hx).ne (OnePoint.coe_injective hx₀)

/-- The forward endpoint of a geodesic line is not on its left ideal arc. -/
@[simp]
theorem smul_infty_notMem_boundaryLeftHalfPlane (g : PSL(2, ℝ)) :
    g • (∞ : OnePoint ℝ) ∉ boundaryLeftHalfPlane g := by
  rw [boundaryLeftHalfPlane, Set.smul_mem_smul_set_iff]
  rintro ⟨x, -, hx⟩
  exact OnePoint.coe_ne_infty x hx

/-- The backward endpoint of a geodesic line is a zero of its side form. -/
theorem sideForm_eq_zero_of_smul_zero_eq {g : PSL(2, ℝ)} {e : ℝ}
    (h : g • ((0 : ℝ) : OnePoint ℝ) = e) : sideForm g e = 0 := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [sideForm_mk_ofReal, (mk_smul_zero_eq_coe_iff.1 h).2]
  ring

/-- The forward endpoint of a geodesic line is a zero of its side form. -/
theorem sideForm_eq_zero_of_smul_infty_eq {g : PSL(2, ℝ)} {e : ℝ}
    (h : g • (∞ : OnePoint ℝ) = e) : sideForm g e = 0 := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [sideForm_mk_ofReal, (mk_smul_infty_eq_coe_iff.1 h).2]
  ring

/-! ### The side form in terms of the endpoints -/

/-- A geodesic line running from $`\infty` down to the real point {lean}`e` is the vertical line
$`\operatorname{Re} z = e`, with side form $`e - \operatorname{Re} z`: its left half-plane is
$`\{\operatorname{Re} z > e\}`. -/
theorem sideForm_eq_of_smul_zero_eq_infty {g : PSL(2, ℝ)} {e : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = ∞) (h₁ : g • (∞ : OnePoint ℝ) = e) (z : ℂ) :
    sideForm g z = e - z.re := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [mk_smul_zero_eq_infty_iff] at h₀
  obtain ⟨-, ha⟩ := mk_smul_infty_eq_coe_iff.1 h₁
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [sideForm_mk, h₀, ha]
  rw [h₀, ha] at hdet
  linear_combination (e - z.re) * hdet

/-- A geodesic line running from the real point {lean}`e` up to $`\infty` is the vertical line
$`\operatorname{Re} z = e`, with side form $`\operatorname{Re} z - e`: its left half-plane is
$`\{\operatorname{Re} z < e\}`. -/
theorem sideForm_eq_of_smul_infty_eq_infty {g : PSL(2, ℝ)} {e : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e) (h₁ : g • (∞ : OnePoint ℝ) = ∞) (z : ℂ) :
    sideForm g z = z.re - e := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [mk_smul_infty_eq_infty_iff] at h₁
  obtain ⟨-, hb⟩ := mk_smul_zero_eq_coe_iff.1 h₀
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [sideForm_mk, h₁, hb]
  rw [h₁, hb] at hdet
  linear_combination (z.re - e) * hdet

/-- A geodesic line running from the real point {lean}`e₀` to the real point {lean}`e₁` is the
semicircle on the diameter $`[e_0, e_1]`: its side form is a positive multiple of
$`(e_1 - e_0)(\rho^2 - |z - m|^2)`, for the midpoint $`m = (e_0 + e_1) / 2` and the half-length
$`\rho = (e_1 - e_0) / 2`. -/
theorem exists_sideForm_eq_of_smul_zero_of_smul_infty {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, sideForm g z =
      κ * (e₁ - e₀) * (((e₁ - e₀) / 2) ^ 2 - Complex.normSq (z - ((e₀ + e₁) / 2 : ℝ))) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  obtain ⟨hd, hb⟩ := mk_smul_zero_eq_coe_iff.1 h₀
  obtain ⟨hc, ha⟩ := mk_smul_infty_eq_coe_iff.1 h₁
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [ha, hb] at hdet
  refine ⟨(A 1 0 * A 1 1) ^ 2, by positivity, fun z ↦ ?_⟩
  rw [sideForm_mk, ha, hb, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  linear_combination (-(A 1 0 * A 1 1) * (((e₁ - e₀) / 2) ^ 2 - ((z.re - (e₀ + e₁) / 2) *
    (z.re - (e₀ + e₁) / 2) + z.im * z.im))) * hdet

/-- The ideal point $`\infty` lies on the left of the semicircle from {lean}`e₀` to {lean}`e₁`
exactly when the semicircle runs from left to right, $`e_0 < e_1`. -/
theorem infty_mem_boundaryLeftHalfPlane_iff {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) :
    (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane g ↔ e₀ < e₁ := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  obtain ⟨-, hb⟩ := mk_smul_zero_eq_coe_iff.1 h₀
  obtain ⟨hc, ha⟩ := mk_smul_infty_eq_coe_iff.1 h₁
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [ha, hb] at hdet
  rw [boundaryLeftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv,
    OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, neg_eq_zero, hc, ↓reduceIte, Set.mem_image,
    OnePoint.coe_eq_coe, Set.mem_Iio, exists_eq_right]
  have hcd : (e₁ - e₀) * (A 1 0 * A 1 1) = 1 := by linear_combination hdet
  rw [div_neg, neg_lt_zero, div_pos_iff, ← mul_pos_iff, mul_comm]
  exact (pos_iff_pos_of_mul_pos (hcd.symm ▸ one_pos)).symm.trans sub_pos

/-- The real part along the geodesic line of a matrix. -/
private theorem re_geodesicLine_mk (A : SL(2, ℝ)) (t : ℝ) :
    (geodesicLine (A : PSL(2, ℝ)) t).re = (A 0 0 * A 1 0 * Real.exp t ^ 2 + A 0 1 * A 1 1) /
      (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2) := by
  rw [geodesicLine_def, UpperHalfPlane.pslMk_smul, UpperHalfPlane.re,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, mul_zero, Complex.ofReal_im, zero_mul, sub_self, zero_add,
    Complex.normSq_apply, Complex.add_im, Complex.mul_im, add_zero]
  rw [← add_div]
  congr 1 <;> ring

/-- Along the geodesic line from {lean}`e₀` to {lean}`e₁`, the real part is the weighted mean of
{lean}`e₀` and {lean}`e₁` with weights $`d^2` and $`c^2 \exp (2 t)`. -/
private theorem re_geodesicLine_eq_of_smul_zero_of_smul_infty {A : SL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : (A : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = e₀)
    (h₁ : (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = e₁)
    (t : ℝ) : (geodesicLine (A : PSL(2, ℝ)) t).re =
      (e₁ * (A 1 0 ^ 2 * Real.exp t ^ 2) + e₀ * A 1 1 ^ 2) /
        (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2) := by
  obtain ⟨-, hb⟩ := mk_smul_zero_eq_coe_iff.1 h₀
  obtain ⟨-, ha⟩ := mk_smul_infty_eq_coe_iff.1 h₁
  rw [re_geodesicLine_mk, ha, hb]
  ring

/-- Along a semicircle running from {lean}`e₀` to $`e_1 > e_0`, the real part increases strictly. -/
theorem strictMono_re_geodesicLine {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (h : e₀ < e₁) :
    StrictMono fun t ↦ (geodesicLine g t).re := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hd := (mk_smul_zero_eq_coe_iff.1 h₀).1
  have hc := (mk_smul_infty_eq_coe_iff.1 h₁).1
  intro s t hst
  simp only [re_geodesicLine_eq_of_smul_zero_of_smul_infty h₀ h₁]
  have hu : Real.exp s ^ 2 < Real.exp t ^ 2 := by gcongr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : 0 < A 1 0 ^ 2 * A 1 1 ^ 2 * (e₁ - e₀) * (Real.exp t ^ 2 - Real.exp s ^ 2) := by
    have := sub_pos.2 h
    have := sub_pos.2 hu
    positivity
  linear_combination key

/-- Along a semicircle running from {lean}`e₀` to $`e_1 > e_0`, the real part stays above
{lean}`e₀`. -/
theorem lt_re_geodesicLine {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (h : e₀ < e₁)
    (t : ℝ) : e₀ < (geodesicLine g t).re := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hc := (mk_smul_infty_eq_coe_iff.1 h₁).1
  rw [re_geodesicLine_eq_of_smul_zero_of_smul_infty h₀ h₁, lt_div_iff₀ (by positivity)]
  have key : 0 < (e₁ - e₀) * (A 1 0 ^ 2 * Real.exp t ^ 2) := by
    have := sub_pos.2 h
    positivity
  linear_combination key

/-- Along a semicircle running from {lean}`e₀` to $`e_1 > e_0`, the real part stays below
{lean}`e₁`. -/
theorem re_geodesicLine_lt {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (h : e₀ < e₁)
    (t : ℝ) : (geodesicLine g t).re < e₁ := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hd := (mk_smul_zero_eq_coe_iff.1 h₀).1
  rw [re_geodesicLine_eq_of_smul_zero_of_smul_infty h₀ h₁, div_lt_iff₀ (by positivity)]
  have key : 0 < (e₁ - e₀) * A 1 1 ^ 2 := by
    have := sub_pos.2 h
    positivity
  linear_combination key

/-- *A geodesic line between two real points is a semicircle.* The geodesic line running from
{lean}`e₀` to {lean}`e₁` consists of the points {lean}`z` of $`\mathbb{H}` with
$`|z|^2 = (e_0 + e_1) \operatorname{Re} z - e_0 e_1`, that is, on the circle with diameter
$`[e_0, e_1]`. -/
theorem mem_range_geodesicLine_iff_normSq_eq {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) (z : ℍ) :
    z ∈ Set.range (geodesicLine g) ↔ Complex.normSq (z : ℂ) = (e₀ + e₁) * z.re - e₀ * e₁ := by
  obtain ⟨κ, hκ, hs⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h₀ h₁
  have he : e₁ - e₀ ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact OnePoint.coe_ne_infty 0 (smul_left_cancel g (h₀.trans h₁.symm))
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hs, mul_eq_zero,
    or_iff_right (mul_ne_zero hκ.ne' he), Complex.normSq_sub_ofReal, Complex.normSq_apply,
    coe_re, coe_im]
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- Along the geodesic line from {lean}`e₀` to {lean}`e₁`, the squared distance to a real point
{lean}`c` is an affine function of the real part, with slope $`e_0 + e_1 - 2 c`. So a circle centred
at {lean}`c` meets the line in at most one point unless it is concentric with it. -/
theorem normSq_sub_eq_of_mem_range_geodesicLine {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) {z : ℍ}
    (hz : z ∈ Set.range (geodesicLine g)) (c : ℝ) :
    Complex.normSq ((z : ℂ) - c) = (e₀ + e₁ - 2 * c) * z.re + c ^ 2 - e₀ * e₁ := by
  have h := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ z).1 hz
  rw [Complex.normSq_apply, coe_re, coe_im] at h
  rw [Complex.normSq_sub_ofReal, coe_re, coe_im]
  linear_combination h

/-- *The real part is a coordinate along a semicircular geodesic*: two points of the geodesic line
from the real point {lean}`e₀` to the real point {lean}`e₁` with the same real part coincide. -/
theorem injOn_re_range_geodesicLine {g : PSL(2, ℝ)} {e₀ e₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = e₀) (h₁ : g • (∞ : OnePoint ℝ) = e₁) :
    Set.InjOn UpperHalfPlane.re (Set.range (geodesicLine g)) := by
  intro z hz w hw hre
  have hz' := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ z).1 hz
  have hw' := (mem_range_geodesicLine_iff_normSq_eq h₀ h₁ w).1 hw
  rw [Complex.normSq_apply, coe_re, coe_im] at hz' hw'
  -- the heights have the same square, and both are positive
  have him : z.im = w.im := by
    have hsq : (z.im - w.im) * (z.im + w.im) = 0 := by
      linear_combination hz' - hw' + (e₀ + e₁ - z.re - w.re) * hre
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsq).resolve_right (add_pos z.im_pos w.im_pos).ne')
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-! ### Existence and uniqueness from the endpoints -/

/-- An element of $`\operatorname{PSL}(2, \mathbb{R})` fixing the ideal points $`0` and $`\infty` is
a dilation. -/
theorem exists_eq_dilation_of_smul_zero_of_smul_infty {k : PSL(2, ℝ)}
    (h₀ : k • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (h₁ : k • (∞ : OnePoint ℝ) = ∞) :
    ∃ s : ℝ, k = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  induction k using QuotientGroup.induction_on with | H A => ?_
  rw [mk_smul_infty_eq_infty_iff] at h₁
  have h₀₁ : A 0 1 = 0 := by simpa using (mk_smul_zero_eq_coe_iff.1 h₀).2
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [h₁, h₀₁] at hdet
  have h₀₀ : A 0 0 ≠ 0 := by
    rintro h
    simp [h] at hdet
  rcases lt_or_gt_of_ne h₀₀ with hneg | hpos
  · refine ⟨2 * Real.log (-A 0 0), ?_⟩
    rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg A, eq_dilation_two_mul_log (A := -A)
      (by simp [h₁]) (by simp [h₀₁]) (by simpa using hneg)]
    simp
  · exact ⟨_, congrArg _ (eq_dilation_two_mul_log h₁ h₀₁ hpos)⟩

/-- Two elements with the same backward and the same forward endpoint differ by a dilation on the
right: their geodesic lines are reparametrisations of each other. -/
theorem exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq {g g' : PSL(2, ℝ)}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = g' • ((0 : ℝ) : OnePoint ℝ))
    (h₁ : g • (∞ : OnePoint ℝ) = g' • (∞ : OnePoint ℝ)) :
    ∃ s : ℝ, g' = g * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty (k := g⁻¹ * g')
    (by rw [mul_smul, ← h₀, inv_smul_smul]) (by rw [mul_smul, ← h₁, inv_smul_smul])
  exact ⟨s, by rw [← hs, mul_inv_cancel_left]⟩

/-- A geodesic line with forward endpoint $`\infty` is a vertical line: up to reparametrisation, its
element of $`\operatorname{PSL}(2, \mathbb{R})` is a translation. -/
theorem exists_eq_upperRightHom_mul_dilation {g : PSL(2, ℝ)} (hg : g • (∞ : OnePoint ℝ) = ∞) :
    ∃ a s : ℝ, g = upperRightHom a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 fun h : g • ((0 : ℝ) : OnePoint ℝ) = ∞ ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g (h.trans hg.symm))
  obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq (g := upperRightHom a)
    (g' := g) (by rw [upperRightHom_smul_coe, zero_add, ha])
    (by rw [upperRightHom_smul_infty, hg])
  exact ⟨a, s, hs⟩

/-- An element of $`\operatorname{PSL}(2, \mathbb{R})` fixing both endpoints $`g \cdot 0` and
$`g \cdot \infty` of the geodesic line of {lean}`g` is the conjugate by {lean}`g` of a dilation: it
translates along that line. -/
theorem exists_eq_conj_dilation_of_smul_eq_self {k g : PSL(2, ℝ)}
    (h₀ : k • g • ((0 : ℝ) : OnePoint ℝ) = g • ((0 : ℝ) : OnePoint ℝ))
    (h₁ : k • g • (∞ : OnePoint ℝ) = g • (∞ : OnePoint ℝ)) :
    ∃ s : ℝ, k = g * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * g⁻¹ := by
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty (k := g⁻¹ * k * g)
    (by rw [mul_smul, mul_smul, h₀, inv_smul_smul]) (by rw [mul_smul, mul_smul, h₁, inv_smul_smul])
  exact ⟨s, by rw [← hs]; group⟩

/-- *Elements preserving the axis of a dilation.* An element of $`\operatorname{PSL}(2, \mathbb{R})`
conjugating a nontrivial dilation to itself or to its inverse preserves the imaginary axis: it is a
dilation, translating along the axis, or the class of an antidiagonal matrix
{forward_lean}`!![0, b; c, 0]`, exchanging its endpoints $`0` and $`\infty`. -/
theorem exists_eq_dilation_or_antidiag_of_conj_dilation {s : ℝ} (hs : s ≠ 0) {h : PSL(2, ℝ)}
    (hconj : h * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ = dilation s ∨
      h * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) :
    (∃ t : ℝ, h = ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) ∨
      ∃ X : SL(2, ℝ), (X : PSL(2, ℝ)) = h ∧ X 0 0 = 0 ∧ X 1 1 = 0 := by
  induction h using QuotientGroup.induction_on with | H X => ?_
  have hoff : (X * dilation s * X⁻¹) 0 1 = 0 ∧ (X * dilation s * X⁻¹) 1 0 = 0 := by
    rcases hconj with h | h
    · refine Matrix.SpecialLinearGroup.off_diag_eq_zero_of_mk_eq_dilation (t := s) ?_
      rwa [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · refine Matrix.SpecialLinearGroup.off_diag_eq_zero_of_mk_eq_dilation (t := -s) ?_
      rwa [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv]
  rcases Matrix.SpecialLinearGroup.diag_or_antidiag_of_conj_dilation hs hoff.1 hoff.2 with
    ⟨h₀₁, h₁₀⟩ | ⟨h₀₀, h₁₁⟩
  · -- a diagonal matrix fixes `0` and `∞`
    have hdet := X.fin_two_mul_sub_mul_eq_one
    rw [h₀₁, h₁₀, mul_zero, sub_zero] at hdet
    exact Or.inl (exists_eq_dilation_of_smul_zero_of_smul_infty
      (mk_smul_zero_eq_coe_iff.2 ⟨right_ne_zero_of_mul_eq_one hdet, by simp [h₀₁]⟩)
      ((mk_smul_infty_eq_infty_iff X).2 h₁₀))
  · exact Or.inr ⟨X, rfl, h₀₀, h₁₁⟩

/-- *Hyperbolic normal form.* The class in $`\operatorname{PSL}(2, \mathbb{R})` of a matrix of
$`\operatorname{SL}(2, \mathbb{R})` whose trace has absolute value greater than $`2` is conjugate to
a nontrivial dilation: it fixes two distinct ideal points and translates along the geodesic line
joining them. -/
theorem exists_eq_conj_dilation_of_two_lt_abs_trace {A : SL(2, ℝ)}
    (h : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (g : PSL(2, ℝ)) (s : ℝ), s ≠ 0 ∧
      (A : PSL(2, ℝ)) = g * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * g⁻¹ := by
  obtain ⟨ξ, η, hne, hξ, hη⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.exists_ne_smul_eq_self_of_two_lt_abs_trace h
  obtain ⟨g, rfl, rfl⟩ := OnePoint.exists_psl_smul_zero_infty_eq hne
  obtain ⟨s, hs⟩ := exists_eq_conj_dilation_of_smul_eq_self hξ hη
  refine ⟨g, s, ?_, hs⟩
  rintro rfl
  rw [Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one, mul_inv_cancel,
    QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hs
  rcases hs with rfl | rfl <;> norm_num at h

/-- A geodesic line from any point of $`\mathbb{H}` to any ideal point, starting at parameter $`0`.
-/
theorem exists_geodesicLine_zero_eq_and_smul_infty_eq (z : ℍ) (ξ : OnePoint ℝ) :
    ∃ g : PSL(2, ℝ), geodesicLine g 0 = z ∧ g • (∞ : OnePoint ℝ) = ξ := by
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  set w : ℍ := k⁻¹ • z
  refine ⟨k * (upperRightHom w.re * ↑(dilation (Real.log w.im))), ?_, ?_⟩
  · have hw : w.re +ᵥ dilation (Real.log w.im) • UpperHalfPlane.I = w := by
      apply UpperHalfPlane.coe_injective
      rw [UpperHalfPlane.coe_vadd, coe_dilation_smul, Real.exp_log w.im_pos, UpperHalfPlane.coe_I]
      apply Complex.ext <;> simp
    rw [geodesicLine_zero, mul_smul, mul_smul, UpperHalfPlane.pslMk_smul,
        TauCeti.UpperHalfPlane.upperRightHom_smul, hw,
      smul_inv_smul]
  · rw [mul_smul, mul_smul, dilation_smul_infty, upperRightHom_smul_infty, hk]

/-- An element of $`\operatorname{PSL}(2, \mathbb{R})` is determined by the point of its geodesic
line at parameter $`0` together with its forward endpoint. -/
theorem eq_of_geodesicLine_zero_eq_of_smul_infty_eq {g g' : PSL(2, ℝ)}
    (h₀ : geodesicLine g 0 = geodesicLine g' 0) (h₁ : g • (∞ : OnePoint ℝ) = g' • ∞) :
    g = g' := by
  rw [geodesicLine_zero, geodesicLine_zero, ← inv_smul_eq_iff, ← mul_smul] at h₀
  obtain ⟨θ, hθ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I h₀
  have h₁' : (g'⁻¹ * g) • (∞ : OnePoint ℝ) = ∞ := by rw [mul_smul, h₁, inv_smul_smul]
  rw [hθ, mk_smul_infty_eq_infty_iff] at h₁'
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    neg_eq_zero] at h₁'
  have hcos : Real.cos θ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ - Real.sin θ * h₁'
  rw [← inv_mul_eq_one, ← inv_inv g', ← mul_inv_rev, inv_eq_one, hθ]
  -- `sin θ = 0`, so `cos θ = ±1` and the rotation is `±1`, trivial in `PSL(2, ℝ)`
  rcases sq_eq_one_iff.1 hcos with h | h
  · have hrot : Matrix.SpecialLinearGroup.rotation θ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h₁']
    rw [hrot, QuotientGroup.mk_one]
  · have hrot : Matrix.SpecialLinearGroup.rotation θ = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h₁']
    rw [hrot, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_infty)
open Matrix.SpecialLinearGroup (dilation)

/-- The affine map {lean}`toPoint A`,
$`z \mapsto \operatorname{Re} A + \operatorname{Im} A \cdot z`, fixes the ideal point $`\infty`. -/
@[simp]
theorem toPoint_smul_infty (A : ℍ) : toPoint A • (∞ : OnePoint ℝ) = ∞ := by
  -- `toPoint A` is the translation by `Re A` after the dilation by `Im A`, by faithfulness
  have h : toPoint A = upperRightHom A.re * ↑(dilation (Real.log A.im)) := by
    refine FaithfulSMul.eq_of_smul_eq_smul fun z ↦ UpperHalfPlane.coe_injective ?_
    rw [coe_toPoint_smul, mul_smul, UpperHalfPlane.pslMk_smul,
        TauCeti.UpperHalfPlane.upperRightHom_smul,
      UpperHalfPlane.coe_vadd, coe_dilation_smul, Real.exp_log A.im_pos, add_comm]
  rw [h, mul_smul, dilation_smul_infty, upperRightHom_smul_infty]

end UpperHalfPlane
