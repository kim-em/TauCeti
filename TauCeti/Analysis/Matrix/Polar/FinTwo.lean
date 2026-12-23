/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.SpecialLinear
public import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar decomposition of $`\operatorname{SL}(2, \mathbb{k})` in closed form

In size two the square root of a positive semidefinite matrix $`H` of determinant one is
{name}`CFC.sqrt` $`H = (H + 1) / \sqrt{\operatorname{tr} H + 2}`
({name}`Matrix.PosSemidef.sqrt_fin_two_of_det_eq_one`, a case of
{name}`Matrix.PosSemidef.sqrt_fin_two`), since the Cayley–Hamilton identity $`H^2 = (tr H) H - 1`
gives $`(H + 1)^2 = (tr H + 2) H`. For a matrix $`g` whose determinant has norm one, such as
$`g \in \operatorname{SL}(2, \mathbb{k})`, $`H = g g^{\mathsf{H}}` and $`H = g^{\mathsf{H}} g` have
determinant one, so the two positive factors of the polar decompositions
$`g = \sqrt{g g^{\mathsf{H}}}\, U = U \sqrt{g^{\mathsf{H}} g}` are

$`\sqrt{g g^{\mathsf{H}}} = (g g^{\mathsf{H}} + 1) / \sqrt{\operatorname{tr}(g g^{\mathsf{H}}) + 2}`,
$`\sqrt{g^{\mathsf{H}} g} = (g^{\mathsf{H}} g + 1) / \sqrt{\operatorname{tr}(g^{\mathsf{H}} g) + 2}`

({forward}`Matrix.sqrt_mul_star_fin_two_of_norm_det_eq_one`,
{forward}`Matrix.sqrt_star_mul_fin_two_of_norm_det_eq_one`). These are the square roots of the
continuous functional calculus, so the explicit formula computes the positive factors of
{module}`TauCeti.Analysis.Matrix.Polar`, rather than giving another square root. The two traces
agree,
$`\operatorname{tr}(g g^{\mathsf{H}}) = \operatorname{tr}(g^{\mathsf{H}} g) = \sum |g_{ij}|^2`.

The unitary factor is then explicit as well. Multiplying the Cayley–Hamilton identity
$`(g g^{\mathsf{H}})^2 = t\, g g^{\mathsf{H}} - 1` on the right by $`(g^{-1})^{\mathsf{H}}` gives
$`g g^{\mathsf{H}} g = t\, g - (g^{-1})^{\mathsf{H}}`, so
$`(g g^{\mathsf{H}} + 1)(g + (g^{-1})^{\mathsf{H}}) = (t + 2) g`, and the polar retraction
$`\operatorname{SL}(2, \mathbb{k}) \to \operatorname{SU}(2)` of
{module}`TauCeti.Analysis.Matrix.Polar.SpecialLinear` is

$`U = (g + (g^{-1})^{\mathsf{H}}) / \sqrt{\operatorname{tr}(g g^{\mathsf{H}}) + 2}`

({forward}`Matrix.SpecialLinearGroup.coe_polarRetraction_fin_two`). For $`g = [[a, b], [c, d]]` this
is the matrix
$`[[a + \operatorname{conj}(d), b - \operatorname{conj}(c)], [c - \operatorname{conj}(b), d + \operatorname{conj}(a)]]`
divided by $`\sqrt{|a|^2 + |b|^2 + |c|^2 + |d|^2 + 2}`, in the standard form
$`[[\alpha, \beta], [-\operatorname{conj}(\beta), \operatorname{conj}(\alpha)]]` of a matrix of
$`\operatorname{SU}(2)`. The formula is visibly continuous and odd in $`g`, in accordance with
{name}`Matrix.SpecialLinearGroup.coe_polarRetraction_neg`.

For example, for $`g = \operatorname{diag}(2, 1/2)` the trace of
$`g g^{\mathsf{H}} = \operatorname{diag}(4, 1/4)` is $`17/4`, so
$`\sqrt{\operatorname{tr}(g g^{\mathsf{H}}) + 2} = 5/2` and
$`\sqrt{g g^{\mathsf{H}}} = (\operatorname{diag}(4, 1/4) + 1) / (5/2) = \operatorname{diag}(2, 1/2) = g`,
a positive matrix with unitary factor $`1`.

*The normalized segment.* With $`g = U P` the right polar decomposition,
$`P = \sqrt{g^{\mathsf{H}} g}`, the positive factor is contracted to $`1` along the segment from
$`P` to $`1`, rescaled to determinant one:

$`Q_s = ((1 - s) P + s) / \sqrt{\det((1 - s) P + s)}`, for $`0 \le s \le 1`.

The matrix $`(1 - s) P + s` is positive definite, so its determinant is a positive real number and
$`Q_s` is a positive-definite matrix of determinant one, with $`Q_0 = P` and $`Q_1 = 1`. So
$`g_s = U Q_s` stays in $`\operatorname{SL}(2, \mathbb{k})`; it is the polar decomposition of
$`g_s`, which keeps the unitary factor $`U` of $`g`
({forward}`Matrix.SpecialLinearGroup.polarRetraction_polarSegmentHomotopy`) and has positive factor
$`Q_s` ({forward}`Matrix.SpecialLinearGroup.sqrt_star_mul_self_polarSegmentHomotopy`). For
$`g \in \operatorname{SU}(2)`, $`P = 1` and $`g_s = g` throughout. This gives a strong deformation
retraction {forward}`Matrix.SpecialLinearGroup.polarSegmentHomotopy` of
$`\operatorname{SL}(2, \mathbb{k})` onto $`\operatorname{SU}(2)` by explicit algebraic formulas in
the entries of $`g`, continuous by inspection of the formula for $`P`, with no matrix powers
$`P^{1 - s}` as in the polar homotopy {name}`Matrix.SpecialLinearGroup.polarHomotopy`.

Left multiplication by $`k \in \operatorname{SU}(2)` fixes $`g^{\mathsf{H}} g` and multiplies $`U`
by $`k`, so the deformation commutes with it, and in particular with the center $`\{\pm 1\}`. It
therefore descends to the projective special linear group
({name}`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`), as a strong deformation retraction
{forward}`Matrix.ProjectiveSpecialLinearGroup.polarSegmentHomotopy` of
$`\operatorname{PSL}(2, \mathbb{k})` onto the projective special unitary group
$`\operatorname{PSU}(2)`. For $`\mathbb{k} = \mathbb{C}` this is the Möbius group of the Riemann
sphere deformed onto its rotation group.

## Main results

* {forward}`Matrix.sqrt_mul_star_fin_two_of_norm_det_eq_one`,
  {forward}`Matrix.sqrt_star_mul_fin_two_of_norm_det_eq_one`: the positive factors of the polar
  decompositions of a matrix whose determinant has norm one.
* {forward}`Matrix.SpecialLinearGroup.coe_polarRetraction_fin_two`: the unitary factor of
  $`g \in \operatorname{SL}(2, \mathbb{k})` is
  $`(g + (g^{-1})^{\mathsf{H}}) / \sqrt{\operatorname{tr}(g g^{\mathsf{H}}) + 2}`.
* {forward}`Matrix.SpecialLinearGroup.polarSegmentHomotopy`: the normalized-segment deformation
  retraction of $`\operatorname{SL}(2, \mathbb{k})` onto $`\operatorname{SU}(2)`, with its formula
  {forward (full := Matrix.SpecialLinearGroup.coe_polarSegmentHomotopy_apply)}`coe_polarSegmentHomotopy_apply`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.polarSegmentHomotopy`: its descent to
  $`\operatorname{PSL}(2, \mathbb{k})`.

## References

* Bernard W. Levinger, _The square root of a $`2 \times 2` matrix_, Mathematics Magazine *53*
  (1980), 222–224.
* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5 (the polar decomposition).
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *The left positive factor of a matrix of determinant of norm one.* If $`|\det A| = 1`, as for
$`A \in \operatorname{SL}(2, \mathbb{k})`, then
$`\sqrt{A A^{\mathsf{H}}} = (A A^{\mathsf{H}} + 1) / \sqrt{\operatorname{tr}(A A^{\mathsf{H}}) + 2}`.
-/
theorem sqrt_mul_star_fin_two_of_norm_det_eq_one {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : ‖A.det‖ = 1) :
    CFC.sqrt (A * star A) = (√(RCLike.re (A * star A).trace + 2))⁻¹ • (A * star A + 1) :=
  (nonneg_iff_posSemidef.1 (mul_star_self_nonneg A)).sqrt_fin_two_of_det_eq_one
    (by rw [det_mul_star, hA, RCLike.ofReal_one, one_pow])

/-- *The right positive factor of a matrix of determinant of norm one.* If $`|\det A| = 1`, as for
$`A \in \operatorname{SL}(2, \mathbb{k})`, then
$`\sqrt{A^{\mathsf{H}} A} = (A^{\mathsf{H}} A + 1) / \sqrt{\operatorname{tr}(A^{\mathsf{H}} A) + 2}`.
-/
theorem sqrt_star_mul_fin_two_of_norm_det_eq_one {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : ‖A.det‖ = 1) :
    CFC.sqrt (star A * A) = (√(RCLike.re (star A * A).trace + 2))⁻¹ • (star A * A + 1) := by
  have h := sqrt_mul_star_fin_two_of_norm_det_eq_one (A := star A)
    (by rwa [star_eq_conjTranspose, det_conjTranspose, norm_star])
  rwa [star_star] at h

end Matrix

namespace Matrix.SpecialLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For $`g \in \operatorname{SL}(2, \mathbb{k})`,
$`(g g^{\mathsf{H}} + 1)(g + (g^{-1})^{\mathsf{H}}) = (\operatorname{tr}(g g^{\mathsf{H}}) + 2) g`:
by Cayley–Hamilton,
$`g g^{\mathsf{H}} g = \operatorname{tr}(g g^{\mathsf{H}})\, g - (g^{-1})^{\mathsf{H}}`. -/
private theorem mul_star_add_one_mul_add_star_inv (g : SpecialLinearGroup (Fin 2) 𝕜) :
    ((g : Matrix (Fin 2) (Fin 2) 𝕜) * star (g : Matrix (Fin 2) (Fin 2) 𝕜) + 1) *
        ((g : Matrix (Fin 2) (Fin 2) 𝕜) +
          star ((g⁻¹ : SpecialLinearGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜)) =
      (((g : Matrix (Fin 2) (Fin 2) 𝕜) * star (g : Matrix (Fin 2) (Fin 2) 𝕜)).trace + 2) •
        (g : Matrix (Fin 2) (Fin 2) 𝕜) := by
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := (g : Matrix (Fin 2) (Fin 2) 𝕜)
  set B : Matrix (Fin 2) (Fin 2) 𝕜 :=
    ((g⁻¹ : SpecialLinearGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜)
  have hstar : star A * star B = 1 := by
    rw [← star_mul, ← coe_mul, inv_mul_cancel, coe_one, star_one]
  have h := sq_eq_trace_smul_sub_det_smul_one_fin_two (A * star A)
  rw [det_mul_star, g.norm_det_eq_one, RCLike.ofReal_one, one_pow, one_smul, sq] at h
  -- `A Aᴴ A = (A Aᴴ) (A Aᴴ) Bᴴ = tr (A Aᴴ) A - Bᴴ`.
  have hCH : A * (star A * A) = (A * star A).trace • A - star B := by
    calc A * (star A * A) = A * star A * (A * star A) * star B := by
          simp only [Matrix.mul_assoc, hstar, Matrix.mul_one]
      _ = (A * star A).trace • A - star B := by
        rw [h]
        simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.mul_assoc, hstar, Matrix.mul_one,
          Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hCH, hstar, Matrix.mul_one,
    Matrix.one_mul]
  module

/-- *The unitary factor of $`g \in \operatorname{SL}(2, \mathbb{k})`.* The polar retraction
$`\operatorname{SL}(2, \mathbb{k}) \to \operatorname{SU}(2)` sends {lean}`g` to
$`(g + (g^{-1})^{\mathsf{H}}) / \sqrt{\operatorname{tr}(g g^{\mathsf{H}}) + 2}`. -/
theorem coe_polarRetraction_fin_two (g : SpecialLinearGroup (Fin 2) 𝕜) :
    (polarRetraction (Fin 2) 𝕜 g : Matrix (Fin 2) (Fin 2) 𝕜) =
      (√(RCLike.re ((g : Matrix (Fin 2) (Fin 2) 𝕜) * star (g : Matrix (Fin 2) (Fin 2) 𝕜)).trace +
          2))⁻¹ •
        ((g : Matrix (Fin 2) (Fin 2) 𝕜) + star ((g⁻¹ : SpecialLinearGroup (Fin 2) 𝕜) :
          Matrix (Fin 2) (Fin 2) 𝕜)) := by
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := (g : Matrix (Fin 2) (Fin 2) 𝕜)
  have hP := Matrix.sqrt_mul_star_fin_two_of_norm_det_eq_one (A := A) g.norm_det_eq_one
  have hid := mul_star_add_one_mul_add_star_inv g
  obtain ⟨t, ht0, ht⟩ := RCLike.nonneg_iff_exists_ofReal.mp
    (nonneg_iff_posSemidef.1 (mul_star_self_nonneg A)).trace_nonneg
  rw [← ht, RCLike.ofReal_re] at hP ⊢
  rw [← ht, ← RCLike.ofReal_ofNat, ← RCLike.ofReal_add, ← RCLike.real_smul_eq_coe_smul] at hid
  set c := √(t + 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hcc : c * c = t + 2 := Real.mul_self_sqrt (by linarith)
  have hc2 : c⁻¹ * c⁻¹ * (t + 2) = 1 := by
    rw [← hcc]
    field_simp
  -- The left polar decomposition `A = √(A Aᴴ) U`, and the same equation for the explicit matrix.
  have hPU : CFC.sqrt (A * star A) * (polarRetraction (Fin 2) 𝕜 g : Matrix (Fin 2) (Fin 2) 𝕜) =
      A := by
    rw [coe_polarRetraction_apply]
    simpa only [coe_GL_coe_matrix] using Units.sqrt_mul_star_mul_polarUnitary (toGL g)
  have hPV : CFC.sqrt (A * star A) * (c⁻¹ • (A + star ((g⁻¹ : SpecialLinearGroup (Fin 2) 𝕜) :
      Matrix (Fin 2) (Fin 2) 𝕜))) = A := by
    rw [hP, smul_mul_smul_comm, hid, smul_smul, hc2, one_smul]
  -- The positive factor is invertible, so it can be cancelled.
  have hunit : IsUnit (CFC.sqrt (A * star A)) := by
    simpa only [coe_GL_coe_matrix] using
      (GeneralLinearGroup.posDef_sqrt_mul_star (toGL g)).isUnit
  exact hunit.mul_left_cancel (hPU.trans hPV.symm)

end Matrix.SpecialLinearGroup

/-! ### The normalized-segment deformation -/

open scoped unitInterval ContinuousMap Matrix.Norms.L2Operator

namespace Matrix.SpecialLinearGroup

open Matrix.specialUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The trace $`t` of $`g^{\mathsf{H}} g` is nonnegative, so $`t + 2 > 0`. -/
private theorem re_trace_star_mul_self_add_two_pos (g : SpecialLinearGroup (Fin 2) 𝕜) :
    0 < RCLike.re (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g).trace + 2 := by
  have h := (RCLike.nonneg_iff.1
    (nonneg_iff_posSemidef.1 (star_mul_self_nonneg (g : Matrix (Fin 2) (Fin 2) 𝕜))).trace_nonneg).1
  linarith

/-- For $`0 \le s \le 1`, the point $`(1 - s) \cdot \sqrt{g^{\mathsf{H}} g} + s \cdot 1` of the
segment from the positive factor of {lean}`g` to $`1` is positive definite. -/
private theorem posDef_segment (g : SpecialLinearGroup (Fin 2) 𝕜) (s : I) :
    ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
      (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).PosDef := by
  rcases (unitInterval.le_one s).lt_or_eq with hs | hs
  · exact ((GeneralLinearGroup.posDef_sqrt_star_mul (toGL g)).smul (sub_pos.2 hs)).add_posSemidef
      (PosSemidef.one.smul (unitInterval.nonneg s))
  · simpa [hs] using PosDef.one

/-- The determinant of the point at time {lean}`s` of the segment from $`\sqrt{g^{\mathsf{H}} g}` to
$`1` has positive real part. -/
private theorem re_det_segment_pos (g : SpecialLinearGroup (Fin 2) 𝕜) (s : I) :
    0 < RCLike.re ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
      (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).det :=
  (RCLike.pos_iff.1 (posDef_segment g s).det_pos).1

/-- The point at time {lean}`s` of the segment from the positive factor $`\sqrt{g^{\mathsf{H}} g}`
to $`1`, divided by the square root of its determinant. -/
private def segmentFactor (g : SpecialLinearGroup (Fin 2) 𝕜) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) 𝕜 :=
  (√(RCLike.re ((1 - s) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
      s • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).det))⁻¹ •
    ((1 - s) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
      s • (1 : Matrix (Fin 2) (Fin 2) 𝕜))

private theorem posDef_segmentFactor (g : SpecialLinearGroup (Fin 2) 𝕜) (s : I) :
    (segmentFactor g s).PosDef :=
  (posDef_segment g s).smul (inv_pos.2 (Real.sqrt_pos.2 (re_det_segment_pos g s)))

private theorem det_segmentFactor (g : SpecialLinearGroup (Fin 2) 𝕜) (s : I) :
    (segmentFactor g s).det = 1 := by
  obtain ⟨d, hd0, hd⟩ := RCLike.pos_iff_exists_ofReal.mp (posDef_segment g s).det_pos
  rw [segmentFactor, RCLike.real_smul_eq_coe_smul (K := 𝕜), det_smul, ← hd]
  simp [← RCLike.ofReal_pow, hd0.le, hd0.ne']

private theorem segmentFactor_zero (g : SpecialLinearGroup (Fin 2) 𝕜) :
    segmentFactor g 0 = CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) := by
  simp [segmentFactor, det_sqrt_star_mul_self]

private theorem segmentFactor_one (g : SpecialLinearGroup (Fin 2) 𝕜) : segmentFactor g 1 = 1 := by
  simp [segmentFactor]

/-- The segment factor is continuous in the time and the matrix: the positive factor is given by the
explicit formula {name}`Matrix.sqrt_star_mul_fin_two_of_norm_det_eq_one`, and the determinant stays
positive. -/
private theorem continuous_segmentFactor :
    Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 => segmentFactor p.2 p.1 := by
  have hg : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 =>
      (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) :=
    continuous_subtypeVal.comp continuous_snd
  have hH : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 =>
      star (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * p.2 :=
    hg.star.mul hg
  have hP : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 =>
      CFC.sqrt (star (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * p.2) := by
    have h : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 =>
        (√(RCLike.re (star (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * p.2).trace + 2))⁻¹ •
          (star (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * p.2 + 1) :=
      (Continuous.inv₀ (Real.continuous_sqrt.comp
        ((RCLike.continuous_re.comp hH.matrix_trace).add continuous_const))
          fun p => (Real.sqrt_pos.2 (re_trace_star_mul_self_add_two_pos p.2)).ne').smul
            (hH.add continuous_const)
    exact h.congr fun p =>
      (Matrix.sqrt_star_mul_fin_two_of_norm_det_eq_one p.2.norm_det_eq_one).symm
  have hs : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 => (p.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hM : Continuous fun p : I × SpecialLinearGroup (Fin 2) 𝕜 =>
      (1 - (p.1 : ℝ)) • CFC.sqrt (star (p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * p.2) +
        (p.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
    ((continuous_const.sub hs).smul hP).add (hs.smul continuous_const)
  refine (Continuous.inv₀ (Real.continuous_sqrt.comp (RCLike.continuous_re.comp hM.matrix_det))
    fun p => ?_).smul hM
  exact (Real.sqrt_pos.2 (re_det_segment_pos p.2 p.1)).ne'

/-- Left multiplication by a special unitary matrix fixes the positive factor
$`\sqrt{g^{\mathsf{H}} g}`, hence the segment factor. -/
private theorem segmentFactor_toSL_mul (k : specialUnitaryGroup (Fin 2) 𝕜)
    (g : SpecialLinearGroup (Fin 2) 𝕜) (s : ℝ) :
    segmentFactor (toSL k * g) s = segmentFactor g s := by
  simp only [segmentFactor, star_mul_self_toSL_mul]

/-- The positive factor of a special unitary matrix is $`1`, hence so is its segment factor. -/
private theorem segmentFactor_toSL (k : specialUnitaryGroup (Fin 2) 𝕜) (s : ℝ) :
    segmentFactor (toSL k) s = 1 := by
  have h := star_mul_self_toSL_mul k 1
  rw [mul_one, coe_one, star_one, mul_one] at h
  simp only [segmentFactor, h, CFC.sqrt_one, ← add_smul, sub_add_cancel, one_smul, det_one,
    RCLike.one_re, Real.sqrt_one, inv_one]

variable (𝕜) in
/-- *$`\operatorname{SL}(2, \mathbb{k})` deformation retracts onto $`\operatorname{SU}(2)` along
normalized segments.* Write $`g = U P` with $`U` the polar retraction and
$`P = \sqrt{g^{\mathsf{H}} g}`. At time $`s` the homotopy is $`g_s = U Q_s` with
$`Q_s = ((1 - s) P + s) / \sqrt{\det((1 - s) P + s)}`, which runs from the identity to the polar
retraction followed by the inclusion $`\operatorname{SU}(2) \to \operatorname{SL}(2, \mathbb{k})`,
and fixes $`\operatorname{SU}(2)` throughout. -/
def polarSegmentHomotopy :
    (ContinuousMap.id (SpecialLinearGroup (Fin 2) 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ :
        C(specialUnitaryGroup (Fin 2) 𝕜, SpecialLinearGroup (Fin 2) 𝕜)).comp
          (polarRetraction (Fin 2) 𝕜))
      (Set.range toSL) where
  toFun p := ⟨(polarRetraction (Fin 2) 𝕜 p.2 : Matrix (Fin 2) (Fin 2) 𝕜) * segmentFactor p.2 p.1,
    by rw [det_mul, (mem_specialUnitaryGroup_iff.1 (polarRetraction (Fin 2) 𝕜 p.2).property).2,
      det_segmentFactor, one_mul]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp
      ((polarRetraction (Fin 2) 𝕜).continuous.comp continuous_snd)).mul continuous_segmentFactor
  map_zero_left g := Subtype.ext <| by
    simp only [ContinuousMap.id_apply]
    rw [Set.Icc.coe_zero, segmentFactor_zero, coe_polarRetraction_mul_sqrt_star_mul_self]
  map_one_left g := Subtype.ext <| by simp [segmentFactor_one]
  prop' s := by
    rintro _ ⟨k, rfl⟩
    refine Subtype.ext ((congrArg (· * segmentFactor (toSL k) s)
      (congrArg Subtype.val (polarRetraction_toSL k))).trans ?_)
    rw [segmentFactor_toSL, mul_one, ContinuousMap.id_apply, coe_toSL]

/-- The normalized-segment homotopy at time {lean}`s` is $`U Q_s`, in terms of the segment factor.
-/
private theorem coe_polarSegmentHomotopy_apply' (s : I) (g : SpecialLinearGroup (Fin 2) 𝕜) :
    (polarSegmentHomotopy 𝕜 (s, g) : Matrix (Fin 2) (Fin 2) 𝕜) =
      (polarRetraction (Fin 2) 𝕜 g : Matrix (Fin 2) (Fin 2) 𝕜) * segmentFactor g s :=
  (rfl)

/-- The normalized-segment homotopy at time {lean}`s` is $`U Q_s`, where $`U` is the polar
retraction, $`P = \sqrt{g^{\mathsf{H}} g}` and
$`Q_s = ((1 - s) P + s) / \sqrt{\det((1 - s) P + s)}`. -/
@[simp]
theorem coe_polarSegmentHomotopy_apply (s : I) (g : SpecialLinearGroup (Fin 2) 𝕜) :
    (polarSegmentHomotopy 𝕜 (s, g) : Matrix (Fin 2) (Fin 2) 𝕜) =
      (polarRetraction (Fin 2) 𝕜 g : Matrix (Fin 2) (Fin 2) 𝕜) *
        ((√(RCLike.re ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
            (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).det))⁻¹ •
          ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
            (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))) :=
  (rfl)

/-- The right polar decomposition of the normalized-segment homotopy at time {lean}`s`:
$`g_s = U Q_s` has unitary factor $`U` and positive factor $`Q_s`. -/
private theorem polarUnitary_eq_and_sqrt_star_mul_eq_polarSegmentHomotopy (s : I)
    (g : SpecialLinearGroup (Fin 2) 𝕜) :
    (toGL (polarSegmentHomotopy 𝕜 (s, g))).polarUnitary = (toGL g).polarUnitary ∧
      CFC.sqrt (star ((toGL (polarSegmentHomotopy 𝕜 (s, g)) : GL (Fin 2) 𝕜) :
          Matrix (Fin 2) (Fin 2) 𝕜) * (toGL (polarSegmentHomotopy 𝕜 (s, g)) : GL (Fin 2) 𝕜)) =
        segmentFactor g s :=
  ((toGL (polarSegmentHomotopy 𝕜 (s, g))).mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq
    (posDef_segmentFactor g s).posSemidef.nonneg).1
      (by rw [coe_GL_coe_matrix, coe_polarSegmentHomotopy_apply', coe_polarRetraction_apply])

/-- The normalized-segment homotopy keeps the unitary polar factor: $`g_s = U Q_s` has unitary
factor $`U`. -/
@[simp]
theorem polarRetraction_polarSegmentHomotopy (s : I) (g : SpecialLinearGroup (Fin 2) 𝕜) :
    polarRetraction (Fin 2) 𝕜 (polarSegmentHomotopy 𝕜 (s, g)) = polarRetraction (Fin 2) 𝕜 g := by
  refine Subtype.ext ?_
  rw [coe_polarRetraction_apply, coe_polarRetraction_apply,
    (polarUnitary_eq_and_sqrt_star_mul_eq_polarSegmentHomotopy s g).1]

/-- The positive polar factor of the normalized-segment homotopy at time {lean}`s` is
$`Q_s = ((1 - s) P + s) / \sqrt{\det((1 - s) P + s)}`, where $`P = \sqrt{g^{\mathsf{H}} g}`. -/
theorem sqrt_star_mul_self_polarSegmentHomotopy (s : I) (g : SpecialLinearGroup (Fin 2) 𝕜) :
    CFC.sqrt (star (polarSegmentHomotopy 𝕜 (s, g) : Matrix (Fin 2) (Fin 2) 𝕜) *
        polarSegmentHomotopy 𝕜 (s, g)) =
      (√(RCLike.re ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
          (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).det))⁻¹ •
        ((1 - (s : ℝ)) • CFC.sqrt (star (g : Matrix (Fin 2) (Fin 2) 𝕜) * g) +
          (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
  have h := (polarUnitary_eq_and_sqrt_star_mul_eq_polarSegmentHomotopy s g).2
  rwa [coe_GL_coe_matrix] at h

/-- The normalized-segment homotopy commutes with left multiplication by $`\operatorname{SU}(2)`. -/
theorem polarSegmentHomotopy_toSL_mul (s : I) (k : specialUnitaryGroup (Fin 2) 𝕜)
    (g : SpecialLinearGroup (Fin 2) 𝕜) :
    polarSegmentHomotopy 𝕜 (s, toSL k * g) = toSL k * polarSegmentHomotopy 𝕜 (s, g) := by
  refine Subtype.ext ?_
  rw [coe_polarSegmentHomotopy_apply', coe_mul, coe_polarSegmentHomotopy_apply',
    polarRetraction_toSL_mul, segmentFactor_toSL_mul, Submonoid.coe_mul, coe_toSL, mul_assoc]

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.specialUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- *$`\operatorname{PSL}(2, \mathbb{k})` deformation retracts onto $`\operatorname{PSU}(2)` along
normalized segments*: the homotopy induced by the normalized-segment homotopy of
$`\operatorname{SL}(2, \mathbb{k})`, which commutes with the center $`\{\pm 1\}`. It runs from the
identity to the polar retraction followed by the inclusion
$`\operatorname{PSU}(2) \to \operatorname{PSL}(2, \mathbb{k})`, and fixes $`\operatorname{PSU}(2)`
throughout. -/
def polarSegmentHomotopy :
    (ContinuousMap.id (ProjectiveSpecialLinearGroup (Fin 2) 𝕜)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup (Fin 2) 𝕜 →* _).range,
          ProjectiveSpecialLinearGroup (Fin 2) 𝕜)).comp
          (polarRetraction (Fin 2) 𝕜))
      ((toPSL : specialUnitaryGroup (Fin 2) 𝕜 →* ProjectiveSpecialLinearGroup (Fin 2) 𝕜).range) :=
  (descendHomotopyRel (SpecialLinearGroup.polarSegmentHomotopy 𝕜)
    fun s k g _ => SpecialLinearGroup.polarSegmentHomotopy_toSL_mul s k g).cast rfl
      (by rw [polarRetraction_eq_descendRetraction])

/-- The normalized-segment homotopy of $`\operatorname{PSL}(2, \mathbb{k})` is induced by that of
$`\operatorname{SL}(2, \mathbb{k})`. -/
@[simp]
theorem polarSegmentHomotopy_mk (s : I) (g : SpecialLinearGroup (Fin 2) 𝕜) :
    polarSegmentHomotopy 𝕜 (s, (g : ProjectiveSpecialLinearGroup (Fin 2) 𝕜)) =
      (SpecialLinearGroup.polarSegmentHomotopy 𝕜 (s, g) : SpecialLinearGroup (Fin 2) 𝕜) :=
  descendHomotopyRel_mk _ _ s g

end Matrix.ProjectiveSpecialLinearGroup
