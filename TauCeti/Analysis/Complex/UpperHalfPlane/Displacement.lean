/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.MetricSpace.IsometricSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Displacements and commutator traces in $`\operatorname{SL}(2, \mathbb{R})`

For $`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{R})` the
hyperbolic distance moved by the base point $`I` is determined by the sum of the squares of the
entries: $`\operatorname{cosh}(\operatorname{dist}(g \cdot I, I)) = (a^2 + b^2 + c^2 + d^2) / 2`.

From this we compute two quantities attached to an element $`g` fixing a point $`z \in \mathbb{H}`,
that is, an elliptic element or $`\pm1`. Write $`\kappa = (4 - tr^2 g) / 2`, so that
$`\kappa = 2 \sin^2 \theta` when $`g` acts as the rotation through angle $`2\theta` about $`z`.

* *Displacement.* $`g` moves a point $`w` a distance $`\delta` with
  $`\operatorname{cosh}(\delta) = 1 + \kappa \operatorname{sinh}^2(\operatorname{dist}(w, z))`. This
  is the hyperbolic law of cosines for the isosceles triangle $`z, w, g \cdot w`.
* *Commutator trace.* For every $`h \in \operatorname{SL}(2, \mathbb{R})`,
  $`\operatorname{tr}[g, h] = 2 + \kappa (\operatorname{cosh}(\operatorname{dist}(h \cdot z, z)) - 1)`.

Both are proved by conjugating $`z` to $`I`, where $`g` becomes {forward_lean}`!![a, b; -b, a]` with
$`a^2 + b^2 = 1`. They are the computations behind Jørgensen's inequality for elliptic elements.

For arbitrary $`g, h \in \operatorname{SL}(2, \mathbb{R})` and $`z \in \mathbb{H}`, the
displacements $`\delta_g = \operatorname{dist} (g \cdot z) z` and
$`\delta_h = \operatorname{dist} (h \cdot z) z` bound the traces appearing in Jørgensen's
inequality:

* $`tr^2 g - 4 \le 2 (\operatorname{cosh}(\delta_g) - 1)`;
* $`|\operatorname{tr}[g, h] - 2| \le 4 (\operatorname{cosh}(\delta_g) \operatorname{cosh}(\delta_h) - 1)`.

At $`z = I`, write $`g = p + q J + r S_1 + s S_2` with $`J` the rotation generator and $`S_1`,
$`S_2` the traceless symmetric matrices {lean}`!![1, 0; 0, -1]` and {lean}`!![0, 1; 1, 0]`. Then
$`\operatorname{cosh}(\delta_g) = 1 + 2 (r^2 + s^2)`, and
$`\operatorname{tr}[g, h] - 2 = -\det(g h - h g)` is
$`4 ((q' s - q s')^2 + (q r' - q' r)^2 - (r s' - s r')^2)`, which vanishes when both elements are
rotations about $`I`. These bounds feed the Margulis lemma for Fuchsian groups.

Two further computations concern elements translating along the imaginary axis or reversing it. The
dilation $`z \mapsto \exp s \cdot z` moves $`z` a distance $`\delta` with
$`\operatorname{cosh}(\delta) = 1 + (\operatorname{cosh}(s) - 1) (1 + (\operatorname{Re} z / \operatorname{Im} z)^2)`;
the quantity $`1 + (\operatorname{Re} z / \operatorname{Im} z)^2` is $`\operatorname{cosh}^2(\rho)`
for the distance $`\rho` from $`z` to the axis. An antidiagonal matrix
{forward_lean}`!![0, b; c, 0]`, which exchanges the endpoints $`0` and $`\infty` of the axis, moves
$`z` a distance $`\delta` with
$`\operatorname{cosh}(\delta) \ge 1 + 2 (\operatorname{Re} z / \operatorname{Im} z)^2`, that is
$`\delta \ge 2 \rho`. Thus points far from the axis are moved far by both kinds of element, except
by dilations with $`s` close to $`0`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.cosh_dist_smul_I`: the distance moved by $`I`, at most the
  logarithm of the sum of the squares of the entries by
  {forward}`Matrix.SpecialLinearGroup.dist_smul_I_le_log`, and by
  {forward}`Matrix.SpecialLinearGroup.dist_smul_I_le_log_int` for an integral matrix.
* {forward}`Matrix.SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self`: the displacement of a point
  by an element fixing $`z`.
* {forward}`Matrix.SpecialLinearGroup.cosh_dist_dilation_smul`: the displacement of a point by a
  dilation, at least $`|s|` by {forward}`Matrix.SpecialLinearGroup.abs_le_dist_dilation_smul`.
* {forward}`Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul`,
  {forward}`Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I`: the same for a conjugate
  $`\sigma (z \mapsto \exp s \cdot z) \sigma^{-1}` in $`\operatorname{PSL}(2, \mathbb{R})`,
  translating along the geodesic through $`\sigma \cdot I`.
* {forward}`Matrix.SpecialLinearGroup.one_add_two_mul_sq_le_cosh_dist_smul`: a lower bound for the
  displacement of a point by an antidiagonal matrix.
* {forward}`Matrix.SpecialLinearGroup.trace_commutatorElement_of_smul_eq_self`: the trace of a
  commutator with an element fixing $`z`.
* {forward}`Matrix.SpecialLinearGroup.trace_sq_sub_four_le`: the trace of an element is controlled
  by the distance it moves any point.
* {forward}`Matrix.SpecialLinearGroup.abs_trace_commutatorElement_sub_two_le`: the trace of a
  commutator is controlled by the distances its two factors move a common point.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.dist_smul_le_dist_smul_of_smul_eq_self`: two
  elements fixing a common point compare their displacements in the same way at every point.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isBounded_setOf_dist_smul_le_of_smul_eq_self`: a
  nontrivial element fixing a point moves only a bounded set of points a bounded distance.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91,
  Springer, 1983, Chapter 7 (the hyperbolic metric and the trigonometry of hyperbolic
  triangles).
-/

public section

open UpperHalfPlane
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups commutatorElement

namespace Matrix.SpecialLinearGroup

/-- *The distance moved by {name}`I`.* For
$`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{R})`,
$`\operatorname{cosh}(\operatorname{dist}(g \cdot I, I)) = (a^2 + b^2 + c^2 + d^2) / 2`. -/
theorem cosh_dist_smul_I (g : SL(2, ℝ)) :
    Real.cosh (dist (g • I) I) = (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) / 2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hz : ((g • I : ℍ) : ℂ) = (g 0 0 * Complex.I + g 0 1) / (g 1 0 * Complex.I + g 1 1) := by
    simp [coe_specialLinearGroup_apply]
  have hD : g 1 1 ^ 2 + g 1 0 ^ 2 ≠ 0 := by
    intro h
    have h0 : g 1 0 = 0 := by nlinarith
    have h1 : g 1 1 = 0 := by nlinarith
    rw [h0, h1] at hdet
    simp at hdet
  have hre : (g • I).re = (g 0 0 * g 1 0 + g 0 1 * g 1 1) / (g 1 1 ^ 2 + g 1 0 ^ 2) := by
    rw [← coe_re, hz, Complex.div_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.normSq_apply,
      Complex.add_im, Complex.mul_im, add_zero]
    field_simp
    ring
  have him : (g • I).im = 1 / (g 1 1 ^ 2 + g 1 0 ^ 2) := by
    rw [MulAction.compHom_smul_def, im_smul_eq_div_normSq]
    simp [denom, Complex.normSq_apply, sq]
  rw [cosh_dist', hre, him]
  simp only [I_re, sub_zero, one_div, inv_pow, I_im, one_pow, mul_one]
  field_simp
  linear_combination -(g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet

/-- The distance moved by {name}`I` is at most the logarithm of the sum of the squares of the
entries: $`\operatorname{dist} (g \cdot I) I \le \log (a^2 + b^2 + c^2 + d^2)` for
$`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{R})`, since
$`\exp \delta \le 2 \operatorname{cosh}(\delta)`
({name}`Matrix.SpecialLinearGroup.cosh_dist_smul_I`). -/
theorem dist_smul_I_le_log (g : SL(2, ℝ)) :
    dist (g • I) I ≤ Real.log (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) := by
  have h := cosh_dist_smul_I g
  rw [Real.cosh_eq] at h
  have h₁ := Real.exp_pos (dist (g • I) I)
  have h₂ := Real.exp_pos (-dist (g • I) I)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- The integral case of {name}`Matrix.SpecialLinearGroup.dist_smul_I_le_log`: for
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`,
$`\operatorname{dist} (\gamma \cdot I) I \le \log (a^2 + b^2 + c^2 + d^2)`. -/
theorem dist_smul_I_le_log_int (γ : SL(2, ℤ)) :
    dist (γ • I) I ≤ Real.log ((γ 0 0 ^ 2 + γ 0 1 ^ 2 + γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by
  have h := dist_smul_I_le_log (map (Int.castRingHom ℝ) γ)
  rw [map_intCastRingHom_smul] at h
  simpa using h

/-- The base-point displacement of a conjugate of {forward_lean}`k = !![a, b; -b, a]`:
$`N(B k B^{-1}) - 2 = b^2 (N(B)^2 - 4)`, where $`N` is the sum of the squares of the entries. -/
private theorem sumSq_conj {B k : SL(2, ℝ)} (h₁₁ : k 1 1 = k 0 0) (h₁₀ : k 1 0 = -k 0 1)
    (hab : k 0 0 ^ 2 + k 0 1 ^ 2 = 1) :
    (B * k * B⁻¹) 0 0 ^ 2 + (B * k * B⁻¹) 0 1 ^ 2 + (B * k * B⁻¹) 1 0 ^ 2 +
        (B * k * B⁻¹) 1 1 ^ 2 - 2 =
      k 0 1 ^ 2 * ((B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) ^ 2 - 4) := by
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [coe_mul, coe_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, h₁₁, h₁₀]
  linear_combination (2 - 4 * k 0 1 ^ 2) * (B 0 0 * B 1 1 - B 0 1 * B 1 0 + 1) * hdet +
    2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) ^ 2 * hab

/-- *Displacement by an element fixing a point.* If $`g \in \operatorname{SL}(2, \mathbb{R})` fixes
$`z \in \mathbb{H}`, it moves every $`w \in \mathbb{H}` a hyperbolic distance $`\delta` with
$`\operatorname{cosh}(\delta) = 1 + (4 - \operatorname{tr}^2 g) / 2 \cdot \operatorname{sinh}^2(\operatorname{dist}(w, z))`.
For {lean}`g` acting as the rotation through angle $`2\theta` about {lean}`z` this is
$`\operatorname{cosh}(\delta) = 1 + 2 \sin^2 \theta \operatorname{sinh}^2(\operatorname{dist}(w, z))`.
-/
theorem cosh_dist_smul_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z) (w : ℍ) :
    Real.cosh (dist (g • w) w) =
      1 + (4 - (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) / 2 * Real.sinh (dist w z) ^ 2 := by
  obtain ⟨P, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  obtain ⟨Q, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I w
  -- move `z` to `I`, where `g` becomes `k = !![a, b; -b, a]`
  set k := P⁻¹ * g * P with hk
  have hkI : k • I = I := by
    rw [hk, mul_smul, mul_smul, hz, inv_smul_smul]
  obtain ⟨h₁₁, h₁₀⟩ := (smul_I_eq_I_iff k).1 hkI
  have hab := sq_add_sq_eq_one_of_smul_I_eq_I hkI
  have hg : g = P * k * P⁻¹ := by
    rw [hk]
    group
  have hconj : Q⁻¹ * P * k * (Q⁻¹ * P)⁻¹ = Q⁻¹ * g * Q := by
    rw [hg]
    group
  have hdist₁ : dist (g • Q • I) (Q • I) = dist (((Q⁻¹ * P) * k * (Q⁻¹ * P)⁻¹) • I) I := by
    rw [← dist_smul Q⁻¹, inv_smul_smul, hconj, mul_smul, mul_smul]
  have hdist₂ : dist (Q • I) (P • I) = dist ((Q⁻¹ * P) • I) I := by
    rw [dist_comm, ← dist_smul Q⁻¹, ← mul_smul, inv_smul_smul]
  rw [hdist₁, hdist₂, Real.sinh_sq, cosh_dist_smul_I, cosh_dist_smul_I, hg, trace_mul_mul_inv,
    Matrix.trace_fin_two, h₁₁]
  have := sumSq_conj (B := Q⁻¹ * P) h₁₁ h₁₀ hab
  linear_combination this / 2 +
    (((Q⁻¹ * P) 0 0 ^ 2 + (Q⁻¹ * P) 0 1 ^ 2 + (Q⁻¹ * P) 1 0 ^ 2 + (Q⁻¹ * P) 1 1 ^ 2) ^ 2 / 2 - 2) *
      hab

/-- *The trace of a commutator with an element fixing a point.* If
$`g \in \operatorname{SL}(2, \mathbb{R})` fixes $`z \in \mathbb{H}`, then for every
$`h \in \operatorname{SL}(2, \mathbb{R})`,
$`\operatorname{tr}[g, h] = 2 + (4 - \operatorname{tr}^2 g) / 2 \cdot (\operatorname{cosh}(\operatorname{dist}(h \cdot z, z)) - 1)`.
-/
theorem trace_commutatorElement_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z)
    (h : SL(2, ℝ)) :
    ((⁅g, h⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 + (4 - (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) / 2 *
        (Real.cosh (dist (h • z) z) - 1) := by
  obtain ⟨P, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  -- move `z` to `I`, where `g` becomes `k = !![a, b; -b, a]` and `h` becomes `X`
  set k := P⁻¹ * g * P with hk
  set X := P⁻¹ * h * P with hX
  have hkI : k • I = I := by
    rw [hk, mul_smul, mul_smul, hz, inv_smul_smul]
  obtain ⟨h₁₁, h₁₀⟩ := (smul_I_eq_I_iff k).1 hkI
  have hab := sq_add_sq_eq_one_of_smul_I_eq_I hkI
  have hcomm : ⁅g, h⁆ = P * ⁅k, X⁆ * P⁻¹ := by
    simp only [hk, hX, commutatorElement_def]
    group
  have hdist : dist (h • P • I) (P • I) = dist (X • I) I := by
    simpa [hX] using (TauCeti.dist_conj_smul P⁻¹ h I).symm
  have hg : P * k * P⁻¹ = g := by
    rw [hk]
    group
  have htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * k 0 0 := by
    rw [← hg, trace_mul_mul_inv, Matrix.trace_fin_two, h₁₁]
    ring
  have hdet := X.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [hcomm, trace_mul_mul_inv, hdist, cosh_dist_smul_I, htr]
  simp only [commutatorElement_def, coe_mul, coe_inv, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.trace_fin_two, h₁₁,
    h₁₀]
  linear_combination 2 * k 0 0 ^ 2 * hdet + (X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2) * hab

/-- The commutator of a noncentral element fixing {lean}`z` with an element moving {lean}`z` is
hyperbolic, with trace strictly greater than two. -/
theorem two_lt_trace_commutatorElement_of_smul_eq_self {g h : SL(2, ℝ)} {z : ℍ}
    (hz : g • z = z) (hg : (g : PSL(2, ℝ)) ≠ 1) (hh : h • z ≠ z) :
    2 < ((⁅g, h⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have hell := (Matrix.isElliptic_iff_abs_trace_lt_two g.det_coe).mp
    (isElliptic_of_smul_eq_self_of_ne_one hz hg)
  have hκ : 0 < (4 - (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) / 2 := by
    nlinarith [sq_abs (g : Matrix (Fin 2) (Fin 2) ℝ).trace,
      abs_nonneg (g : Matrix (Fin 2) (Fin 2) ℝ).trace]
  rw [trace_commutatorElement_of_smul_eq_self hz]
  have := mul_pos hκ (sub_pos.mpr (Real.one_lt_cosh.mpr (dist_ne_zero.mpr hh)))
  linarith

/-! ### Bounds from the displacement of a point -/

/-- The polynomial inequality behind {forward}`abs_trace_commutatorElement_sub_two_le`, in the
coordinates $`g = p + q J + r S_1 + s S_2` adapted to the rotations about {name}`I`: the determinant
condition is $`p^2 + q^2 - r^2 - s^2 = 1`, the displacement of {name}`I` is
$`\operatorname{cosh}(\delta) = p^2 + q^2 + r^2 + s^2`, and the commutator trace is
$`\operatorname{tr}[g, h] = 2 + 4 ((q' s - q s')^2 + (q r' - q' r)^2 - (r s' - s r')^2)`. -/
private theorem abs_commutator_sub_le {p q r s p' q' r' s' : ℝ}
    (h : p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2 = 1) (h' : p' ^ 2 + q' ^ 2 - r' ^ 2 - s' ^ 2 = 1) :
    |(q' * s - q * s') ^ 2 + (q * r' - q' * r) ^ 2 - (r * s' - s * r') ^ 2| ≤
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * (p' ^ 2 + q' ^ 2 + r' ^ 2 + s' ^ 2) - 1 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (q' * s - q * s'), sq_nonneg (q * r' - q' * r),
      sq_nonneg (r * r' + s * s'), sq_nonneg r, sq_nonneg s, sq_nonneg r', sq_nonneg s',
      mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg s))
        (add_nonneg (sq_nonneg r') (sq_nonneg s'))]
  · have hsos : (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * (p' ^ 2 + q' ^ 2 + r' ^ 2 + s' ^ 2) - 1 -
        ((q' * s - q * s') ^ 2 + (q * r' - q' * r) ^ 2 - (r * s' - s * r') ^ 2) =
        2 * (r ^ 2 + s ^ 2) * p' ^ 2 + 2 * (r' ^ 2 + s' ^ 2) * p ^ 2 + (q' * s + q * s') ^ 2 +
          (q * r' + q' * r) ^ 2 + (r * s' - s * r') ^ 2 := by
      linear_combination (p' ^ 2 + q' ^ 2 - r' ^ 2 - s' ^ 2) * h + h'
    nlinarith [hsos, sq_nonneg p, sq_nonneg p', sq_nonneg (q' * s + q * s'),
      sq_nonneg (q * r' + q' * r), sq_nonneg (r * s' - s * r'),
      mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg s)) (sq_nonneg p'),
      mul_nonneg (add_nonneg (sq_nonneg r') (sq_nonneg s')) (sq_nonneg p)]

/-- The case $`z = I` of {forward}`trace_sq_sub_four_le`. -/
private theorem trace_sq_sub_four_le_of_I (g : SL(2, ℝ)) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 ≤ 2 * (Real.cosh (dist (g • I) I) - 1) := by
  have hg := g.det_coe
  rw [Matrix.det_fin_two] at hg
  rw [cosh_dist_smul_I, Matrix.trace_fin_two]
  nlinarith [sq_nonneg (g 0 1 - g 1 0)]

/-- The case $`z = I` of {forward}`abs_trace_commutatorElement_sub_two_le`. -/
private theorem abs_trace_commutatorElement_sub_two_le_of_I (g h : SL(2, ℝ)) :
    |((⁅g, h⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace - 2| ≤
      4 * (Real.cosh (dist (g • I) I) * Real.cosh (dist (h • I) I) - 1) := by
  have hg := g.det_coe
  have hh := h.det_coe
  rw [Matrix.det_fin_two] at hg hh
  have key := abs_commutator_sub_le
    (p := (g 0 0 + g 1 1) / 2) (q := (g 1 0 - g 0 1) / 2) (r := (g 0 0 - g 1 1) / 2)
    (s := (g 0 1 + g 1 0) / 2) (p' := (h 0 0 + h 1 1) / 2) (q' := (h 1 0 - h 0 1) / 2)
    (r' := (h 0 0 - h 1 1) / 2) (s' := (h 0 1 + h 1 0) / 2)
    (by linear_combination hg) (by linear_combination hh)
  rw [trace_commutatorElement_sub_two_fin_two, Matrix.det_fin_two, cosh_dist_smul_I,
    cosh_dist_smul_I]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  -- both sides are `4` times the two sides of `key`, as polynomials in the entries
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

/-- *The trace of an element and the displacement of a point.* For
$`g \in \operatorname{SL}(2, \mathbb{R})` and $`z \in \mathbb{H}`,
$`tr^2 g - 4 \le 2 (\operatorname{cosh}(\operatorname{dist}(g \cdot z, z)) - 1)`. In particular an
element moving some point a small distance has trace close to $`\pm2` unless it is elliptic. -/
theorem trace_sq_sub_four_le (g : SL(2, ℝ)) (z : ℍ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 ≤ 2 * (Real.cosh (dist (g • z) z) - 1) := by
  obtain ⟨P, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  have htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = ((P⁻¹ * g * P : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace := by
    simpa using (trace_mul_mul_inv P⁻¹ g).symm
  -- moving the base point `P • I` to `I` conjugates `g` by `P`
  rw [← inv_inv P, ← TauCeti.dist_conj_smul, inv_inv, htr]
  exact trace_sq_sub_four_le_of_I _

/-- *The commutator trace and the displacement of a point.* For
$`g, h \in \operatorname{SL}(2, \mathbb{R})` and $`z \in \mathbb{H}`,
$`|\operatorname{tr}[g, h] - 2| \le 4 (\operatorname{cosh}(\operatorname{dist}(g \cdot z, z)) \operatorname{cosh}(\operatorname{dist}(h \cdot z, z)) - 1)`.
Thus two elements both moving a common point a small distance have commutator trace close to $`2`,
whatever their rotational parts are. -/
theorem abs_trace_commutatorElement_sub_two_le (g h : SL(2, ℝ)) (z : ℍ) :
    |((⁅g, h⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace - 2| ≤
      4 * (Real.cosh (dist (g • z) z) * Real.cosh (dist (h • z) z) - 1) := by
  obtain ⟨P, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  have hcomm : ⁅g, h⁆ = P * ⁅P⁻¹ * g * P, P⁻¹ * h * P⁆ * P⁻¹ := by
    simp only [commutatorElement_def]
    group
  -- moving the base point `P • I` to `I` conjugates `g` and `h` by `P`
  rw [← inv_inv P, ← TauCeti.dist_conj_smul, ← TauCeti.dist_conj_smul, inv_inv, hcomm,
    trace_mul_mul_inv]
  exact abs_trace_commutatorElement_sub_two_le_of_I _ _

/-- *Displacement by a dilation.* The dilation $`z \mapsto \exp s \cdot z` moves $`z \in \mathbb{H}`
a hyperbolic distance $`\delta` with
$`\operatorname{cosh}(\delta) = 1 + (\operatorname{cosh}(s) - 1) (1 + (\operatorname{Re} z / \operatorname{Im} z)^2)`.
In particular it moves every point of the imaginary axis the distance $`|s|`, and every other point
at least as far. -/
theorem cosh_dist_dilation_smul (s : ℝ) (z : ℍ) :
    Real.cosh (dist (dilation s • z) z) = 1 + (Real.cosh s - 1) * (1 + (z.re / z.im) ^ 2) := by
  have hre : (dilation s • z).re = Real.exp s * z.re := by
    rw [← UpperHalfPlane.coe_re, TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.re_ofReal_mul,
      UpperHalfPlane.coe_re]
  have him : (dilation s • z).im = Real.exp s * z.im := by
    rw [← UpperHalfPlane.coe_im, TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.im_ofReal_mul,
      UpperHalfPlane.coe_im]
  rw [cosh_dist', hre, him, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- The dilation $`z \mapsto \exp s \cdot z` moves every point of $`\mathbb{H}` at least the
distance $`|s|`. -/
theorem abs_le_dist_dilation_smul (s : ℝ) (z : ℍ) : |s| ≤ dist (dilation s • z) z := by
  have h : Real.cosh |s| ≤ Real.cosh (dist (dilation s • z) z) := by
    rw [Real.cosh_abs, cosh_dist_dilation_smul]
    nlinarith [Real.one_le_cosh s, sq_nonneg (z.re / z.im)]
  simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 h

/-- The dilation $`z \mapsto \exp s \cdot z` moves {name}`I` exactly the distance $`|s|`. -/
@[simp]
theorem dist_dilation_smul_I (s : ℝ) : dist (dilation s • I) I = |s| := by
  rw [← TauCeti.UpperHalfPlane.geodesicLine_one_eq_dilation_smul_I, ← one_smul PSL(2, ℝ) I,
    ← TauCeti.UpperHalfPlane.geodesicLine_zero, TauCeti.UpperHalfPlane.dist_geodesicLine, sub_zero]

/-- A conjugate $`\sigma (z \mapsto \exp s \cdot z) \sigma^{-1}` in
$`\operatorname{PSL}(2, \mathbb{R})` moves every point of $`\mathbb{H}` at least the distance
$`|s|`. -/
theorem abs_le_dist_conj_dilation_smul (σ : PSL(2, ℝ)) (s : ℝ) (z : ℍ) :
    |s| ≤ dist ((σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) • z) z := by
  rw [TauCeti.dist_conj_smul, UpperHalfPlane.pslMk_smul]
  exact abs_le_dist_dilation_smul s _

/-- A conjugate $`\sigma (z \mapsto \exp s \cdot z) \sigma^{-1}` in
$`\operatorname{PSL}(2, \mathbb{R})` moves $`\sigma \cdot I` exactly the distance $`|s|`. -/
theorem dist_conj_dilation_smul_smul_I (σ : PSL(2, ℝ)) (s : ℝ) :
    dist ((σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) • σ • I) (σ • I) = |s| := by
  rw [TauCeti.dist_conj_smul, inv_smul_smul, UpperHalfPlane.pslMk_smul, dist_dilation_smul_I]

/-- *Displacement by an antidiagonal matrix.* A matrix
$`g = \begin{pmatrix} 0 & b \\ c & 0 \end{pmatrix} \in \operatorname{SL}(2, \mathbb{R})`, acting as
$`z \mapsto -b^2 / z` and so exchanging the endpoints $`0` and $`\infty` of the imaginary axis,
moves $`z \in \mathbb{H}` a hyperbolic distance $`\delta` with
$`\operatorname{cosh}(\delta) \ge 1 + 2 (\operatorname{Re} z / \operatorname{Im} z)^2`. -/
theorem one_add_two_mul_sq_le_cosh_dist_smul {g : SL(2, ℝ)} (h₀₀ : g 0 0 = 0) (h₁₁ : g 1 1 = 0)
    (z : ℍ) : 1 + 2 * (z.re / z.im) ^ 2 ≤ Real.cosh (dist (g • z) z) := by
  have hdet : g 0 1 * g 1 0 = -1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two, h₀₀, h₁₁] at this
    linarith
  have hb : g 0 1 ≠ 0 := by
    rintro h
    simp [h] at hdet
  have hc : g 1 0 ≠ 0 := by
    rintro h
    simp [h] at hdet
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hcoe : ((g • z : ℍ) : ℂ) = -(g 0 1 ^ 2 : ℝ) / z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [h₀₀, h₁₁]
    have hc' : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    field_simp
    have : ((g 0 1 : ℝ) : ℂ) * (g 1 0 : ℂ) = -1 := by exact_mod_cast hdet
    push_cast
    linear_combination (z : ℂ) * (g 0 1 : ℂ) * this
  have hre : (g • z).re = -(g 0 1 ^ 2) * z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [← UpperHalfPlane.coe_re, hcoe]
    simp only [Complex.div_re, Complex.neg_re, Complex.ofReal_re, coe_re, neg_mul,
      Complex.normSq_apply, coe_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul,
      zero_div, add_zero]
    ring
  have him : (g • z).im = g 0 1 ^ 2 * z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [← UpperHalfPlane.coe_im, hcoe]
    simp only [Complex.div_im, Complex.neg_im, Complex.ofReal_im, neg_zero, coe_re, zero_mul,
      Complex.normSq_apply, coe_im, zero_div, Complex.neg_re, Complex.ofReal_re, neg_mul, zero_sub]
    ring
  have hy := z.im_pos
  have hr : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  rw [cosh_dist', hre, him, le_div_iff₀ (by positivity), div_pow]
  field_simp
  -- the difference of the two sides is a positive multiple of `(|z|² - b²)²`
  nlinarith [sq_nonneg (z.re ^ 2 + z.im ^ 2 - g 0 1 ^ 2), mul_pos hr hy]

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- *Elements fixing a common point compare their displacements uniformly.* If
$`g, k \in \operatorname{PSL}(2, \mathbb{R})` fix $`w \in \mathbb{H}` and {lean}`g` moves some point
$`y_0 \ne w` at most as far as {lean}`k` does, then {lean}`g` moves every point of $`\mathbb{H}` at
most as far as {lean}`k` does. Indeed each of them moves {lean}`y` a distance $`\delta` with
$`\operatorname{cosh}(\delta) = 1 + \kappa \operatorname{sinh}^2(\operatorname{dist}(y, w))`, for a
constant $`\kappa` depending only on the element
({name}`Matrix.SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self`). -/
theorem dist_smul_le_dist_smul_of_smul_eq_self {g k : PSL(2, ℝ)} {w y₀ : ℍ} (hg : g • w = w)
    (hk : k • w = w) (hy₀ : y₀ ≠ w) (h : dist (g • y₀) y₀ ≤ dist (k • y₀) y₀) (y : ℍ) :
    dist (g • y) y ≤ dist (k • y) y := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective k
  simp only [UpperHalfPlane.pslMk_smul] at hg hk h ⊢
  have hA := SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self hg
  have hB := SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self hk
  have hs₀ : 0 < Real.sinh (dist y₀ w) ^ 2 := pow_pos (Real.sinh_pos_iff.2 (dist_pos.2 hy₀)) 2
  have h₀ : Real.cosh (dist (A • y₀) y₀) ≤ Real.cosh (dist (B • y₀) y₀) :=
    Real.cosh_le_cosh.2 (by simpa only [abs_dist] using h)
  rw [hA, hB] at h₀
  have h₁ : Real.cosh (dist (A • y) y) ≤ Real.cosh (dist (B • y) y) := by
    rw [hA, hB]
    have := le_of_mul_le_mul_right (by linarith) hs₀
    nlinarith [sq_nonneg (Real.sinh (dist y w))]
  simpa only [abs_dist] using Real.cosh_le_cosh.1 h₁

/-- *A nontrivial element fixing a point moves far points far.* If $`g \ne 1` in
$`\operatorname{PSL}(2, \mathbb{R})` fixes $`w \in \mathbb{H}`, then the points moved a distance at
most {lean}`ε` by {lean}`g` form a bounded set. Indeed {lean}`g` moves $`y` a distance $`\delta`
with $`\operatorname{cosh}(\delta) = 1 + \kappa \operatorname{sinh}^2(\operatorname{dist}(y, w))`
for a constant $`\kappa > 0` ({name}`Matrix.SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self`). -/
theorem isBounded_setOf_dist_smul_le_of_smul_eq_self {g : PSL(2, ℝ)} (hg₁ : g ≠ 1) {w : ℍ}
    (hg : g • w = w) (ε : ℝ) : Bornology.IsBounded {y : ℍ | dist (g • y) y ≤ ε} := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hκ := SpecialLinearGroup.cosh_dist_smul_of_smul_eq_self
    ((UpperHalfPlane.pslMk_smul A w).symm.trans hg)
  set κ := (4 - (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) / 2
  -- `κ > 0`, since `g` moves every point other than `w`
  obtain ⟨y₀, hy₀⟩ := exists_ne w
  have hne : (A : PSL(2, ℝ)) • y₀ ≠ y₀ := fun h ↦
    hg₁ (eq_one_of_smul_eq_self_of_smul_eq_self hg h hy₀)
  have h₁ := Real.one_lt_cosh.2 (dist_ne_zero.2 hne)
  rw [UpperHalfPlane.pslMk_smul, hκ y₀] at h₁
  have hκ₀ : 0 < κ := pos_of_mul_pos_left (by linarith) (sq_nonneg _)
  refine (Metric.isBounded_closedBall (x := w) (r := √((Real.cosh ε - 1) / κ))).subset
    fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq, UpperHalfPlane.pslMk_smul] at hy
  have hc : Real.cosh (dist (A • y) y) ≤ Real.cosh ε :=
    Real.cosh_le_cosh.2 (by rw [abs_dist]; exact hy.trans (le_abs_self ε))
  rw [hκ y] at hc
  have hd : dist y w ≤ Real.sinh (dist y w) := Real.self_le_sinh_iff.2 dist_nonneg
  have h := Real.abs_le_sqrt (x := dist y w) (y := (Real.cosh ε - 1) / κ) (by
    rw [le_div_iff₀ hκ₀]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) hκ₀.le])
  rwa [abs_dist] at h

end Matrix.ProjectiveSpecialLinearGroup
