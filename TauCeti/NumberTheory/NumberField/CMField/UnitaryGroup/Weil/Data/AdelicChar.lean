/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Normalization
import scripts.DocRoles

set_option doc.verso true

/-!
# A scalar determined by its modulus and phase

For Weil data with splitting character $`\upsilon` and adelic character
$`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}`, a complex number $`c` with $`|c|^2 = |d|` at an
idele class $`d`, and $`c \operatorname{conj}(m) > 0` for some $`m` with $`m \upsilon(d) \ge 0`, is
$`\chi_{\mathbb{A}}(d)^{-1}`.

## Main results

* {forward}`TauCeti.WeilData.eq_inv_adelicChar_of_norm_sq_of_phase`.
* {forward}`TauCeti.WeilData.infinityType_adelicChar`: the infinity type of
  $`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}` is algebraic, with exponent $`0` on $`\Phi` and
  $`-1` on the conjugate embeddings.
* {forward}`TauCeti.WeilData.adelicChar_mk`: at the class of an idele $`d`,
  $`\chi_{\mathbb{A}}(d) = \upsilon(d) / \sqrt{|}d|`.
* {forward}`TauCeti.WeilData.adelicChar_of_mem_normOneIdeles`: on the norm-one ideles,
  $`\chi_{\mathbb{A}} = \upsilon`.

## References

Ported from the source's lemma determining a scalar by its modulus and phase in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The algebraic infinity type
{forward}`TauCeti.WeilData.infinityType_adelicChar` adapts the source's algebraic finite-idele
character and the source's lemma on its exponent in grh-lean. The evaluations
{forward}`TauCeti.WeilData.adelicChar_mk` and
{forward}`TauCeti.WeilData.adelicChar_of_mem_normOneIdeles` are steps of the proofs of
[New.Space.Splitting.homSource_zeroTerm_pairWeil][MixedModel-309] and the source's zero-term
lemma for the target side of the Weil pairing in
[src/Lib/Weil/DualPair/MixedModel.lean][MixedModel] of the riemann-hypothesis repository at
commit [bc0e48a9c6][riemannhypothesis-bc0e48a].

[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[MixedModel]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean
[MixedModel-309]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean#L309
-/

public section

open NumberField IsDedekindDomain ComplexOrder
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

open GlobalNumberFields in
/-- *A scalar determined by its modulus and phase.* Let {lean}`d` be an idele class and {lean}`c`,
{lean}`m` complex numbers with $`|c|^2 = |d|`, $`m \upsilon(d) \ge 0` and
$`c \operatorname{conj}(m) > 0`. Then $`c = \chi_{\mathbb{A}}(d)^{-1}`, where
$`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}`. -/
theorem eq_inv_adelicChar_of_norm_sq_of_phase {c m : ℂ} (d : IdeleClassGroup (𝓞 E) E)
    (h_abs : ‖c‖ ^ 2 = ((ideleClassNorm d : NNReal) : ℝ)) (h_phase : 0 < c * conj m)
    (h_sign : 0 ≤ m * W.υ d) :
    c = (W.adelicChar d : ℂ)⁻¹ := by
  set u : ℂ := (W.υ d : ℂ) with hu_def
  set N : ℝ := ((ideleClassNorm d : NNReal) : ℝ) with hN_def
  have hu_norm : ‖u‖ = 1 := W.isSplitting.norm_apply d
  have hu : conj u * u = 1 := by
    rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  -- `c conj m = I` is a positive real.
  obtain ⟨hPre, hPim⟩ := Complex.lt_def.1 h_phase
  set I : ℝ := (c * conj m).re
  have hI : 0 < I := by simpa using hPre
  have hP : c * conj m = I := Complex.ext (by simp [I]) (by simpa using hPim.symm)
  -- `m u = r` is a nonnegative real, so `conj m = r u`.
  obtain ⟨hre, him⟩ := Complex.le_def.1 h_sign
  set r : ℝ := (m * u).re
  have hr0 : 0 ≤ r := by simpa using hre
  have hr : (r : ℂ) = m * u :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, ← him, Complex.zero_im])
  have hm : conj m = r * u := by
    calc conj m = conj m * (conj u * u) := by rw [hu, mul_one]
      _ = conj (m * u) * u := by rw [map_mul]; ring
      _ = r * u := by rw [← hr, Complex.conj_ofReal]
  -- Hence `c u = s` with `s = I / r > 0`.
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr0 fun h ↦ hI.ne ?_
    rw [← Complex.ofReal_inj, ← hP, hm, ← h, Complex.ofReal_zero, zero_mul, mul_zero]
  set s : ℝ := I / r
  have hs : 0 < s := div_pos hI hr_pos
  have hcu : c * u = s := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hr_pos.ne'), ← hP, hm]
    ring
  -- `|c| = s`, so `s² = N`.
  have hsN : s ^ 2 = N := by
    rw [← h_abs, ← mul_one ‖c‖, ← hu_norm, ← norm_mul, hcu, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hN : (N : ℂ) ^ (-(2⁻¹ : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by
    have h2 : (-(2⁻¹ : ℂ)) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ← hsN, ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity),
      show (2⁻¹ : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hs.le two_ne_zero]
  rw [W.adelicChar_apply, ← hu_def, ← hN_def, hN, eq_comm, inv_eq_of_mul_eq_one_left]
  rw [← mul_assoc, hcu, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]

open scoped Classical in
/-- The infinity type of $`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}` is algebraic, with exponent
$`0` on {lean}`Φ` and $`-1` on the conjugate embeddings. -/
@[simp]
theorem infinityType_adelicChar :
    W.adelicChar.infinityType =
      GlobalNumberFields.AlgebraicInfinityType.toContinuous (fun φ ↦ if φ ∈ Φ then 0 else -1) := by
  rw [adelicChar_def]
  exact W.isSplitting.infinityType_mul_normPow_neg_half

open GlobalNumberFields in
/-- At the class of an idele {lean}`d`, $`\chi_{\mathbb{A}}(d) = \upsilon(d) / \sqrt{|}d|`. -/
theorem adelicChar_mk (d : IdeleGroup (𝓞 E) E) :
    (W.adelicChar (d : IdeleClassGroup (𝓞 E) E) : ℂ) =
      W.υ d * ((√((ideleNorm d : NNReal) : ℝ) : ℝ) : ℂ)⁻¹ := by
  have hpos : 0 < ((ideleNorm d : NNReal) : ℝ) := by
    simp
  rw [adelicChar_apply, ideleClassNorm_mk, Complex.cpow_neg, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hpos.le]
  norm_num

open GlobalNumberFields _root_.NumberField.IsCMField in
/-- On a norm-one idele {lean}`d`, one whose norm to the maximal real subfield is $`1`, the
character $`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}` is the splitting character {name}`υ`. -/
theorem adelicChar_of_mem_normOneIdeles {d : IdeleGroup (𝓞 E) E}
    (hd : d ∈ normOneIdeles (maximalRealSubfield E) E) :
    (W.adelicChar (d : IdeleClassGroup (𝓞 E) E) : ℂ) = W.υ d := by
  rw [adelicChar_apply, ideleClassNorm_mk, ideleNorm_eq_one_of_normOneIdeles ⟨d, hd⟩]
  simp

end TauCeti.WeilData

