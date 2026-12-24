/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensionless spectral gap of the open chain

For $`N \ge 2`, on the open $`N`-site chain the two lowest levels of $`H = -t \cdot A(P_N)`
($`t > 0`) are $`-2 t \cos (\pi / (N + 1))` and $`-2 t \cos (2\pi / (N + 1))` (Brouwer–Haemers,
*Spectra of Graphs*, Springer Universitext (2012), §1.4.4, p. 9), so their difference in units of
$`t` is {forward_lean (ns := TauCeti.TightBinding)}`chainSpectralGap N`. Positivity is the strict
antitonicity of the path eigenvalue parametrization
({name}`TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div`).

## Main results

* {forward (full := TauCeti.TightBinding.chainSpectralGap_def)}`chainSpectralGap_def` : unfolding
  equation of {forward_lean (ns := TauCeti.TightBinding)}`chainSpectralGap N`.
* {forward (full := TauCeti.TightBinding.chainSpectralGap_pos)}`chainSpectralGap_pos` : positive for
  $`1 \le N`.
* {forward (full := TauCeti.TightBinding.chainSpectralGap_four)}`chainSpectralGap_four` :
  $`\varphi - (\varphi - 1) = 1` at $`N = 4`
  ({name (full := SimpleGraph.largestEigenvalue_pathGraph_four)}`largestEigenvalue_pathGraph_four`).
-/

public section

namespace TauCeti.TightBinding

open Real

/-- Dimensionless spectral gap $`2 \cos (\pi / (N + 1)) - 2 \cos (2\pi / (N + 1))` of the open
chain, in units of the hopping $`|t|`; it is the gap between the two largest eigenvalues of
$`A(P_N)` for $`2 \le N` (for $`N = 1` the chain has a single level and the formula is only a
number). -/
noncomputable def chainSpectralGap (N : ℕ) : ℝ :=
  2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1))

/-- Evaluation of {lean}`chainSpectralGap N`. -/
theorem chainSpectralGap_def (N : ℕ) : chainSpectralGap N =
    2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1)) := by
  rfl

/-- The open-chain spectral gap is positive for $`1 \le N`. -/
theorem chainSpectralGap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < chainSpectralGap N := by
  -- The gap is the drop `f 0 - f 1` of the strictly antitone path parametrization.
  have hmono := TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div N
  have hlt : (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) 1 <
      (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) 0 :=
    hmono (Nat.zero_le N) hN (by norm_num)
  simp only [] at hlt
  have e0 : π * (((0 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = π / ((N : ℝ) + 1) := by
    push_cast
    ring
  have e1 : π * (((1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = 2 * π / ((N : ℝ) + 1) := by
    push_cast
    ring
  rw [e0, e1] at hlt
  rw [chainSpectralGap]
  linarith

/-- At $`N = 4` the spectral gap is $`\varphi - (\varphi - 1) = 1`. -/
@[simp]
theorem chainSpectralGap_four : chainSpectralGap 4 = 1 := by
  have hφ : 2 * cos (π / 5) = goldenRatio := by
    rw [← SimpleGraph.largestEigenvalue_pathGraph_four, SimpleGraph.largestEigenvalue_pathGraph]
    norm_num
  -- Doubled-angle form for `cos_two_mul`.
  have e : 2 * π / 5 = 2 * (π / 5) := by ring
  have h2 : 2 * cos (2 * π / 5) = goldenRatio ^ 2 - 2 := by
    rw [← hφ, e, cos_two_mul]; ring
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [chainSpectralGap, h5, h2, hφ, goldenRatio_sq]
  ring

end TauCeti.TightBinding
