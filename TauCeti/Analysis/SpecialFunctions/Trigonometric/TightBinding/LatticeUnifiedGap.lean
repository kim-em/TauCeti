/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.ChainSpectralGap
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.CoherenceConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensionless mass constant, unified lattice gap, and Mandelstam–Tamm ratio

The dimensionless mass constant is $`\operatorname{massConstantSq}(d) = C_N(d)^2 - 1`, where
{forward_lean (ns := TauCeti.TightBinding)}`coherenceConstantSq d` is a closed form in the size $`d`
only; for $`2 \le d` and nonzero hopping it is the squared energy–position uncertainty ratio of the
maximal-current state on the $`d`-site open chain. The unified lattice gap is
{forward_lean (ns := TauCeti.TightBinding)}`min (chainSpectralGap N) (massConstantSq d)`, coupling
the spectral gap {forward_lean (ns := TauCeti.TightBinding)}`chainSpectralGap` of
$`H = -t \cdot A(P_N)` with {forward (full := TauCeti.TightBinding.massConstantSq)}`massConstantSq`.

Positivity $`1 < C_N(d)^2` for $`4 \le d` is
{name (full := TauCeti.TightBinding.one_lt_coherenceConstantSq)}`one_lt_coherenceConstantSq`
({module}`TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.CoherenceConstant`).

## Main results

* {forward (full := TauCeti.TightBinding.massConstantSq_def)}`massConstantSq_def`: unfolding
  equation of {forward_lean (ns := TauCeti.TightBinding)}`massConstantSq d`.
* {forward (full := TauCeti.TightBinding.massConstantSq_two)}`massConstantSq_two`,
  {forward (full := TauCeti.TightBinding.massConstantSq_three)}`massConstantSq_three`,
  {forward (full := TauCeti.TightBinding.massConstantSq_four_eq)}`massConstantSq_four_eq`: $`0`,
  $`0`, $`(94 - 42 \sqrt{5}) / 5`.
* {forward (full := TauCeti.TightBinding.massConstantSq_pos)}`massConstantSq_pos`,
  {forward (full := TauCeti.TightBinding.massConstantSq_eq_zero_iff)}`massConstantSq_eq_zero_iff`:
  positive for every $`d \ge 4`, and zero exactly at $`d = 2, 3`.
* {forward (full := TauCeti.TightBinding.latticeUnifiedGap_def)}`latticeUnifiedGap_def`: unfolding
  equation of {forward_lean (ns := TauCeti.TightBinding)}`latticeUnifiedGap N d`.
* {forward (full := TauCeti.TightBinding.latticeUnifiedGap_pos)}`latticeUnifiedGap_pos`,
  {forward (full := TauCeti.TightBinding.latticeUnifiedGap_four_four)}`latticeUnifiedGap_four_four`.
* {forward (full := TauCeti.TightBinding.mandelstamTammRatio_def)}`mandelstamTammRatio_def`:
  unfolding equation of {forward_lean (ns := TauCeti.TightBinding)}`mandelstamTammRatio d`.
* {forward (full := TauCeti.TightBinding.mandelstamTammRatio_two)}`mandelstamTammRatio_two`,
  {forward (full := TauCeti.TightBinding.mandelstamTammRatio_three)}`mandelstamTammRatio_three`,
  {forward (full := TauCeti.TightBinding.mandelstamTammRatio_lt_one)}`mandelstamTammRatio_lt_one`,
  {forward (full := TauCeti.TightBinding.one_sub_mandelstamTammRatio)}`one_sub_mandelstamTammRatio`:
  the closed form $`1 / C_N(d)^2` equals $`1` at $`d = 2, 3`, is below $`1` for every $`d \ge 4`,
  and its deficit is $`\operatorname{massConstantSq}(d) / C_N(d)^2`.

These are size-only closed forms. For at least two sites and nonzero hopping, the Mandelstam–Tamm /
Cramér–Rao ratio $`\langle J\rangle^2 / (4 \operatorname{Var} H \cdot \operatorname{Var} X)` of the
maximal-current state on the $`d`-site open chain equals $`1 / C_N(d)^2`.

## Source and credit

* $`\operatorname{mandelstamTammRatio}(d) = 1 / C_N(d)^2` is the closed form of the ratio studied in
  [leanprover-community/physlib](https://github.com/leanprover-community/physlib) at commit
  [7e0bd142f6](https://github.com/leanprover-community/physlib/commit/7e0bd142f6), author Eduardo Nava-Hernandez (GitHub naype888-cloud): physlib's closed-form lemma
  for the ratio of the maximal-current state ($`= 1 / \operatorname{uncertaintyRatio}^2`), physlib's
  characterization of when the ratio of the maximal-current state equals one ($`N = 2, 3`) and
  physlib's strict bound below one for the ratio of the maximal-current state ($`N \ge 4`) in
  [PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean](https://github.com/leanprover-community/physlib/blob/7e0bd142f6/PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean),
  and the bound {forward_lean (ns := TauCeti.TightBinding)}`mandelstamTammRatio ≤ 1` in
  [Current/MandelstamTamm.lean](https://github.com/leanprover-community/physlib/blob/7e0bd142f6/PhyslibAlpha/CondensedMatter/TightBindingChain/Current/MandelstamTamm.lean).
  The elemental uncertainty behind $`C_N(d)` is physlib pull request
  #1723 ([ElementalUncertainty.lean](https://github.com/leanprover-community/physlib/pull/1723)).
  The physlib statements concern the maximal-current state; here only the size-only closed form and
  its values are proved, from
  {module}`TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.CoherenceConstant`.
* {forward (full := TauCeti.TightBinding.massConstantSq)}`massConstantSq` and
  {forward (full := TauCeti.TightBinding.latticeUnifiedGap)}`latticeUnifiedGap` have no counterpart
  in physlib: they are new here, built from
  {forward_lean (ns := TauCeti.TightBinding)}`coherenceConstantSq` and from
  {forward_lean (ns := TauCeti.TightBinding)}`chainSpectralGap` (Brouwer–Haemers, see
  {module}`TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.ChainSpectralGap`).
-/

public section

namespace TauCeti.TightBinding

open Real

/-- Dimensionless mass constant $`C_N(d)^2 - 1`. -/
noncomputable def massConstantSq (d : ℕ) : ℝ := coherenceConstantSq d - 1

/-- Evaluation of {lean}`massConstantSq d`. -/
theorem massConstantSq_def (d : ℕ) : massConstantSq d = coherenceConstantSq d - 1 := by
  rfl

/-- Unified lattice gap: the smaller of the chain spectral gap and the mass constant. -/
noncomputable def latticeUnifiedGap (N d : ℕ) : ℝ := min (chainSpectralGap N) (massConstantSq d)

/-- Evaluation of {lean}`latticeUnifiedGap N d`. -/
theorem latticeUnifiedGap_def (N d : ℕ) :
    latticeUnifiedGap N d = min (chainSpectralGap N) (massConstantSq d) := by
  rfl

/-- The mass constant vanishes at $`d = 2`. -/
@[simp]
theorem massConstantSq_two : massConstantSq 2 = 0 := by
  rw [massConstantSq, coherenceConstantSq_two, sub_self]

/-- The mass constant vanishes at $`d = 3`. -/
@[simp]
theorem massConstantSq_three : massConstantSq 3 = 0 := by
  rw [massConstantSq, coherenceConstantSq_three, sub_self]

/-- Closed form of the mass constant at $`d = 4`. -/
@[simp]
theorem massConstantSq_four_eq : massConstantSq 4 = (94 - 42 * √5) / 5 := by
  rw [massConstantSq, coherenceConstantSq_four_eq]
  ring

/-- The mass constant is positive for every $`d \ge 4` ({name}`one_lt_coherenceConstantSq`). -/
theorem massConstantSq_pos {d : ℕ} (hd : 4 ≤ d) : 0 < massConstantSq d :=
  sub_pos.mpr (one_lt_coherenceConstantSq d hd)

/-- The mass constant vanishes exactly at $`d = 2, 3`. -/
@[simp]
theorem massConstantSq_eq_zero_iff {d : ℕ} :
    massConstantSq d = 0 ↔ d = 2 ∨ d = 3 := by
  have h0 : massConstantSq 0 = 1 := by
    rw [massConstantSq_def, coherenceConstantSq_def, theta_def]
    norm_num [Real.cos_pi, Real.sin_pi]
  have h1 : massConstantSq 1 = -1 := by
    rw [massConstantSq_def, coherenceConstantSq_def, theta_def]
    norm_num
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    by_cases hd01 : d ≤ 1
    · have hd01' : d = 0 ∨ d = 1 := by have := hd01; omega
      rcases hd01' with rfl | rfl
      · rw [h0] at h; norm_num at h
      · rw [h1] at h; norm_num at h
    · have h4 : 4 ≤ d := by
        have : d ≠ 2 ∧ d ≠ 3 := by simpa using hne
        omega
      exact (massConstantSq_pos h4).ne' h
  · rintro (rfl | rfl)
    exacts [massConstantSq_two, massConstantSq_three]

/-- The unified lattice gap is positive for $`1 \le N` and $`4 \le d`. -/
theorem latticeUnifiedGap_pos {N d : ℕ} (hN : 1 ≤ N) (hd : 4 ≤ d) :
    0 < latticeUnifiedGap N d :=
  lt_min (chainSpectralGap_pos hN) (massConstantSq_pos hd)

/-- At $`N = d = 4` the mass constant is the smaller gap; positivity is
{name}`latticeUnifiedGap_pos`. -/
@[simp]
theorem latticeUnifiedGap_four_four : latticeUnifiedGap 4 4 = massConstantSq 4 := by
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [latticeUnifiedGap, chainSpectralGap_four]
  refine min_eq_right ?_
  rw [massConstantSq_four_eq]
  linarith

/-- The closed form $`1 / C_N(d)^2`, a function of the size {lean}`d` only. For $`2 \le d` and
nonzero hopping it is the Mandelstam–Tamm / Cramér–Rao ratio
$`\langle J\rangle^2 / (4 \operatorname{Var} H \cdot \operatorname{Var} X)` of the maximal-current
state (physlib's closed-form lemma for this ratio in
[MaxCurrentState/MandelstamTamm.lean](https://github.com/leanprover-community/physlib/blob/7e0bd142f6/PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean)). -/
noncomputable def mandelstamTammRatio (d : ℕ) : ℝ := 1 / coherenceConstantSq d

/-- Evaluation of {lean}`mandelstamTammRatio d`. -/
theorem mandelstamTammRatio_def (d : ℕ) :
    mandelstamTammRatio d = 1 / coherenceConstantSq d := by
  rfl

/-- The closed form equals $`1` at $`d = 2`. -/
@[simp]
theorem mandelstamTammRatio_two : mandelstamTammRatio 2 = 1 := by
  rw [mandelstamTammRatio, coherenceConstantSq_two, div_one]

/-- The closed form equals $`1` at $`d = 3`. -/
@[simp]
theorem mandelstamTammRatio_three : mandelstamTammRatio 3 = 1 := by
  rw [mandelstamTammRatio, coherenceConstantSq_three, div_one]

/-- From $`d = 4` on the closed form is below $`1`. -/
theorem mandelstamTammRatio_lt_one {d : ℕ} (hd : 4 ≤ d) : mandelstamTammRatio d < 1 := by
  have h := one_lt_coherenceConstantSq d hd
  rw [mandelstamTammRatio]
  exact (div_lt_one (by linarith)).mpr h

/-- The deficit of the Mandelstam–Tamm ratio is the mass constant over $`C_N(d)^2`
(for {lean}`coherenceConstantSq d ≠ 0`). -/
theorem one_sub_mandelstamTammRatio {d : ℕ} (hC : coherenceConstantSq d ≠ 0) :
    1 - mandelstamTammRatio d = massConstantSq d / coherenceConstantSq d := by
  simpa only [mandelstamTammRatio, massConstantSq] using (one_sub_div (a := (1 : ℝ)) hC)

end TauCeti.TightBinding
