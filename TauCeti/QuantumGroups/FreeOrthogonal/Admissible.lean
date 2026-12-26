/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius.Transpose
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hilbert–Schmidt bound for matrices with $`F \overline{F} = c \cdot 1`

The free orthogonal quantum group $`O_F^+` is defined for an invertible square matrix $`F` whose
product with its entrywise conjugate {name}`Matrix.map` of $`F` by {name}`star` is a real scalar,
$`F \overline{F} = c \cdot 1`. Its fundamental representation has the cup
$`E(1) = \sum_{ij} F_{ji} e_i \otimes e_j`, of squared norm $`\sum_{ij} \|F_{ij}\|^2`, whose zigzag
is $`c` times the identity. For $`c \ne 0`, the normalized cup $`R = E / \sqrt{|}c|` has zigzag sign
$`\operatorname{sign}(c)`, and the pair $`(R, \operatorname{sign}(c) R)` solves the conjugate
equations. The norm product of this pair is $`\sum_{ij} \|F_{ij}\|^2 / |c|`, an upper bound for the
intrinsic dimension of the fundamental representation.

This file proves the arithmetic-geometric mean bound for that quantity: if
$`F \overline{F} = c \cdot 1` for an $`n \times n` matrix $`F`, then
$`n |c| \le \sum_{ij} \|F_{ij}\|^2`, with equality exactly when $`F` is a scalar multiple of a
unitary matrix. The proof rests on the identity
$`\sum_{ij} \|F_{ji} - \varepsilon F_{ij}\|^2 = 2 \left(\sum_{ij} \|F_{ij}\|^2 - \varepsilon \operatorname{re} \operatorname{tr}(F \overline{F})\right)`
for a sign $`\varepsilon` ({name}`Matrix.sum_norm_sub_mul_sq`, from
{module}`TauCeti.Analysis.Matrix.Frobenius.Transpose`): taking $`\varepsilon = 1` for $`c \ge 0` and
$`\varepsilon = -1` otherwise, where $`\operatorname{tr}(F \overline{F}) = n c`, the left side
vanishes exactly when $`F^T = \varepsilon F`, which turns $`F \overline{F} = c \cdot 1` into
$`F F^{H} = |c| \cdot 1`.

## Main statements

* {forward}`Matrix.card_mul_abs_le_sum_norm_sq`: $`n |c| \le \sum_{ij} \|F_{ij}\|^2` when
  $`F \overline{F} = c \cdot 1`.
* {forward}`Matrix.sum_norm_sq_eq_card_mul_abs_iff`: equality holds exactly when $`F` is a scalar
  multiple of a unitary matrix. The intermediate identity $`F F^{H} = |c| \cdot 1` from
  {forward}`Matrix.mul_conjTranspose_eq_of_sum_norm_sq_eq` is used to establish the forward
  direction; {forward}`Matrix.sum_norm_sq_smul_eq_card_mul_abs` proves the reverse direction.

## References

* T. Banica, _Théorie des représentations du groupe quantique compact libre O(n)_,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244, Proposition 1 and Lemma 1.
* S. Malacarne, _Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups_,
  Math. Scand. 122 (2018), 151–160, §2 and Lemma 2.1.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

variable [DecidableEq n] {c : ℝ}

/-- The real part of $`\operatorname{tr}(F \overline{F})` is $`c n` when
{lean}`F * F.map star = c • 1`. -/
private theorem re_trace_mul_map_star {F : Matrix n n 𝕜} (hF : F * F.map star = (c : 𝕜) • 1) :
    RCLike.re (F * F.map star).trace = c * Fintype.card n := by
  rw [hF, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← RCLike.ofReal_natCast,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- If {lean}`F * F.map star = c • 1` for an $`n \times n` matrix {lean}`F`, then $`n |c|` is at
most the squared Hilbert–Schmidt norm $`\sum_{ij} \|F_{ij}\|^2` of {lean}`F`. -/
theorem card_mul_abs_le_sum_norm_sq (F : Matrix n n 𝕜) (hF : F * F.map star = (c : 𝕜) • 1) :
    (Fintype.card n : ℝ) * |c| ≤ ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  have h := norm_trace_mul_le_frobenius_norm F (F.map star)
  rw [hF, trace_smul, trace_one, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
    RCLike.norm_natCast, frobenius_norm_map_eq F star norm_star, ← sq,
    frobenius_norm_sq_eq_sum_norm_sq] at h
  simpa only [mul_comm] using h

/-- If {lean}`F * F.map star = c • 1` and the squared Hilbert–Schmidt norm of {lean}`F` is $`n |c|`,
then $`F F^{H} = |c| \cdot 1`. -/
theorem mul_conjTranspose_eq_of_sum_norm_sq_eq (F : Matrix n n 𝕜)
    (hF : F * F.map star = (c : 𝕜) • 1) (heq : ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c|) :
    F * Fᴴ = ((|c| : ℝ) : 𝕜) • 1 := by
  obtain ⟨ε, hε, hεc⟩ := TauCeti.exists_sq_eq_one_mul_eq_abs c
  -- Equality forces `Fᵀ = ε F`.
  have h : ∑ i, ∑ j, ‖F j i - (ε : 𝕜) * F i j‖ ^ 2 = 0 := by
    rw [F.sum_norm_sub_mul_sq hε, re_trace_mul_map_star hF, ← mul_assoc, hεc, heq]
    ring
  have hT : Fᵀ = (ε : 𝕜) • F := by
    have : ‖Fᵀ - (ε : 𝕜) • F‖ ^ 2 = 0 := by
      simpa only [frobenius_norm_sq_eq_sum_norm_sq, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, transpose_apply] using h
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
  -- So the entrywise conjugate of `F` is `ε • Fᴴ`.
  have hbar : F.map star = (ε : 𝕜) • Fᴴ := by
    rw [← transpose_conjTranspose, hT, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal]
  have h2 := congrArg ((ε : 𝕜) • ·) hF
  simp only [hbar, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, hεc] at h2
  rwa [← sq, hε, RCLike.ofReal_one, one_smul] at h2

/-- If a scalar multiple $`r \cdot U` of a unitary matrix satisfies $`F \overline{F} = c \cdot 1`,
then its squared Hilbert–Schmidt norm is $`n |c|`. -/
theorem sum_norm_sq_smul_eq_card_mul_abs {r : 𝕜} {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hF : r • U * (r • U).map star = (c : 𝕜) • 1) :
    ∑ i, ∑ j, ‖(r • U) i j‖ ^ 2 = Fintype.card n * |c| := by
  have hV : U * U.map star ∈ Matrix.unitaryGroup n 𝕜 :=
    mul_mem hU (Matrix.map_star_mem_unitaryGroup_iff.2 hU)
  -- Taking norms in `hF`, with `U * U.map star` unitary, gives `‖r‖² √n = |c| √n`.
  have h := congrArg norm hF
  rw [Matrix.map_smul' star r U star_mul', Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, norm_smul, norm_mul, norm_star, norm_smul, RCLike.norm_ofReal,
    frobenius_norm_of_mem_unitaryGroup _ hV,
    frobenius_norm_of_mem_unitaryGroup _ (one_mem _)] at h
  have hn := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  -- Multiplying by `√n`, the squared Hilbert–Schmidt norm `‖r‖² n` of `r • U` is `n |c|`.
  rw [← frobenius_norm_sq_eq_sum_norm_sq, norm_smul, mul_pow,
    frobenius_norm_sq_of_mem_unitaryGroup U hU]
  calc ‖r‖ ^ 2 * Fintype.card n = ‖r‖ * ‖r‖ * √(Fintype.card n) * √(Fintype.card n) := by
        rw [mul_assoc _ √_, hn, sq]
    _ = Fintype.card n * |c| := by rw [h, mul_assoc, hn, mul_comm]

open scoped ComplexOrder in
/-- If {lean}`F * F.map star = c • 1` for an $`n \times n` matrix {lean}`F`, then the squared
Hilbert–Schmidt norm of {lean}`F` equals $`n |c|` exactly when {lean}`F` is a scalar multiple of a
unitary matrix. -/
theorem sum_norm_sq_eq_card_mul_abs_iff (F : Matrix n n 𝕜) (hF : F * F.map star = (c : 𝕜) • 1) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = Fintype.card n * |c| ↔
      ∃ r : 𝕜, ∃ U ∈ Matrix.unitaryGroup n 𝕜, F = r • U := by
  refine ⟨fun heq ↦ ?_, fun ⟨r, U, hU, hrU⟩ ↦ hrU ▸ sum_norm_sq_smul_eq_card_mul_abs hU (hrU ▸ hF)⟩
  have hFF := F.mul_conjTranspose_eq_of_sum_norm_sq_eq hF heq
  have hgram : (((Real.sqrt |c| : 𝕜) • (1 : Matrix n n 𝕜))ᴴ *
      ((Real.sqrt |c| : 𝕜) • 1)) = (Fᴴ)ᴴ * Fᴴ := by
    simp [conjTranspose_smul, smul_smul, Real.mul_self_sqrt (abs_nonneg c), hFF]
  obtain ⟨U, hU⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.1 hgram
  refine ⟨(Real.sqrt |c| : 𝕜), star (U : Matrix n n 𝕜), Unitary.star_mem U.property, ?_⟩
  simpa [conjTranspose_mul, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    Matrix.star_eq_conjTranspose] using congrArg conjTranspose hU

end Matrix
