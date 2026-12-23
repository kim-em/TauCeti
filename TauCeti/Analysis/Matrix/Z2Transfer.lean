/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import scripts.DocRoles

set_option doc.verso true

/-!
# The transfer matrix of a single $`\mathbb{Z}/2` link and the string tension

The transfer matrix of a single $`\mathbb{Z}/2` link at inverse temperature $`\beta` is the
symmetric matrix
$`T_{\beta} = \begin{pmatrix} e^{\beta} & e^{-\beta} \\ e^{-\beta} & e^{\beta} \end{pmatrix}` on
$`\mathcal{l}^2(\mathbb{Z}/2)`. Its eigenvectors are $`|+\rangle = (1, 1)` and
$`|-\rangle = (1, -1)`, with eigenvalues $`2 \cosh(\beta)` and $`2 \sinh(\beta)`. For $`\beta > 0`
the log-ratio of the two eigenvalues is the string tension
$`\sigma_{\beta} = -\log(\operatorname{tanh}(\beta))` of the $`\mathbb{Z}/2` lattice gauge field,
which is positive.

## Main results

* {forward}`TauCeti.z2Transfer`: the transfer matrix $`T_{\beta}`.
* {forward}`TauCeti.z2Transfer_apply_eq`, {forward}`TauCeti.z2Transfer_apply_ne`: the entries of
  $`T_{\beta}`, on and off the diagonal.
* {forward}`TauCeti.z2Transfer_isHermitian`: $`T_{\beta}` is symmetric.
* {forward}`TauCeti.z2Transfer_mulVec_plus`, {forward}`TauCeti.z2Transfer_mulVec_minus`: the two
  eigenpairs.
* {forward}`TauCeti.stringTension`: the string tension $`-\log(\operatorname{tanh}(\beta))`.
* {forward}`TauCeti.stringTension_def`: $`\sigma_{\beta} = -\log(\operatorname{tanh}(\beta))`.
* {forward}`TauCeti.stringTension_pos`: {forward_lean (ns := TauCeti)}`0 < stringTension β` for
  $`0 < \beta`.
* {forward}`TauCeti.exp_neg_stringTension`: $`\exp(-\sigma_{\beta}) = \operatorname{tanh}(\beta)`
  for $`0 < \beta`.
* {forward}`TauCeti.log_cosh_div_sinh_eq_stringTension`: the log-ratio of the eigenvalues is the
  string tension.

## References

* F. J. Wegner, *Duality in generalized Ising models and phase transitions without local order
  parameters*, J. Math. Phys. 12 (1971), 2259–2272.
* J. B. Kogut, _An introduction to lattice gauge theory and spin systems_, Rev. Mod. Phys. 51
  (1979), 659–713, §III.
-/

public section

namespace TauCeti

open Real Matrix

/-- The transfer matrix $`T_{\beta}` of a single $`\mathbb{Z}/2` link on
$`\mathcal{l}^2(\mathbb{Z}/2)`. -/
noncomputable def z2Transfer (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp β, exp (-β); exp (-β), exp β]

/-- The string tension $`\sigma_{\beta} = -\log(\operatorname{tanh}(\beta))`. -/
noncomputable def stringTension (β : ℝ) : ℝ := -log (tanh β)

/-- $`\sigma_{\beta} = -\log(\operatorname{tanh}(\beta))`. -/
theorem stringTension_def (β : ℝ) : stringTension β = -log (tanh β) :=
  (rfl)

/-- Diagonal entries of $`T_{\beta}`. -/
@[simp]
theorem z2Transfer_apply_eq (β : ℝ) (i : Fin 2) : z2Transfer β i i = exp β := by
  fin_cases i <;> simp [z2Transfer]

/-- Off-diagonal entries of $`T_{\beta}`. -/
@[simp]
theorem z2Transfer_apply_ne {β : ℝ} {i j : Fin 2} (h : i ≠ j) :
    z2Transfer β i j = exp (-β) := by
  fin_cases i <;> fin_cases j <;> simp_all [z2Transfer]

/-- $`T_{\beta}` is symmetric. -/
theorem z2Transfer_isHermitian (β : ℝ) : (z2Transfer β).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z2Transfer]

/-- $`T_{\beta} |+\rangle = 2 \cosh(\beta) |+\rangle`. -/
theorem z2Transfer_mulVec_plus (β : ℝ) :
    z2Transfer β *ᵥ ![1, 1] = (2 * cosh β) • ![(1 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [z2Transfer, cosh_eq] <;> ring

/-- $`T_{\beta} |-\rangle = 2 \sinh(\beta) |-\rangle`. -/
theorem z2Transfer_mulVec_minus (β : ℝ) :
    z2Transfer β *ᵥ ![1, -1] = (2 * sinh β) • ![(1 : ℝ), -1] := by
  ext i
  fin_cases i <;> simp [z2Transfer, sinh_eq] <;> ring

/-- The string tension is positive for $`0 < \beta`, since $`0 < \operatorname{tanh}(\beta) < 1`. -/
theorem stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  rw [stringTension_def, neg_pos]
  exact log_neg (tanh_pos_iff.2 hβ) (tanh_lt_one β)

/-- The exponential of the negated string tension recovers {lean}`tanh β`; this is the bridge used
by the area law to write $`\tanh(\beta)^{|S|}` as {forward_lean}`exp (-stringTension β * |S|)`. -/
theorem exp_neg_stringTension {β : ℝ} (hβ : 0 < β) :
    exp (-stringTension β) = tanh β := by
  rw [stringTension_def, neg_neg]
  exact exp_log (tanh_pos_iff.2 hβ)

/-- The log-ratio of the two eigenvalues of $`T_{\beta}` is the string tension. -/
theorem log_cosh_div_sinh_eq_stringTension (β : ℝ) :
    log ((2 * cosh β) / (2 * sinh β)) = stringTension β := by
  rw [mul_div_mul_left _ _ two_ne_zero, stringTension_def, ← log_inv, tanh_eq_sinh_div_cosh,
    inv_div]

end TauCeti
