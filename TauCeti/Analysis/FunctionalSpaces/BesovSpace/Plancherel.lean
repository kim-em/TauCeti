/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of $`B^0_{2,2}` on $`L^2`, with optimal constants

Let $`\varphi` be a bump function on a finite-dimensional real inner product space $`E`, with
inhomogeneous Littlewood–Paley blocks $`\Delta_j` and pieces
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots`, and let $`H` be a complex Hilbert space. An $`L^2`
function $`f` lies in $`B^0_{2,2}` ({name}`MeasureTheory.Lp.memBesov_zero_two_two`), and its Besov
norm is the $`\mathcal{l}^2` norm of the $`L^2` norms of its blocks. On $`L^2` the blocks are the
Fourier multipliers with the symbols $`\psi_j`, so Plancherel's theorem gives

$`\|f\|^2_{B^0_{2,2}} = \sum_j \|\Delta_j f\|_2^2 = \int \Big(\sum_j \psi_j(\xi)^2\Big) \|\mathcal{F} f(\xi)\|^2 \, d\xi`

({forward}`TauCeti.BesovSpace.norm_sq_eq_integral_of_toDistr_eq`). When
$`r_{\mathrm{out}}(\varphi) \le 2\, r_{\mathrm{in}}(\varphi)`, as for a bump equal to $`1` on the
unit ball and supported in the ball of radius $`2`, the sum of squares $`\sum_j \psi_j(\xi)^2` lies
between $`1/2` and $`1` and takes both values, so

$`\|f\|_2^2 / 2 \le \|f\|^2_{B^0_{2,2}} \le \|f\|_2^2`,

and neither constant can be improved
({forward}`TauCeti.BesovSpace.isGreatest_mul_norm_sq_le_norm_sq_of_toDistr_eq`,
{forward}`TauCeti.BesovSpace.isLeast_norm_sq_le_mul_norm_sq_of_toDistr_eq`). So the norms of
$`B^0_{2,2}` and of $`L^2` are equivalent with the optimal constants $`1/\sqrt{2}` and $`1`, the
constants of the $`L^2` Littlewood–Paley square function
({module}`TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction`). They are not equal: the
pieces $`\psi_j` sum to $`1`, but their squares do not.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open MeasureTheory TemperedDistribution
open scoped FourierTransform ENNReal SchwartzMap

namespace TauCeti.BesovSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {φ : ContDiffBump (0 : E)}

/-- On $`L^2` the blocks are the $`L^2` Fourier multipliers $`P_j` with the symbols $`\psi_j`, so
the squared norm of an element of $`B^0_{2,2}` with $`L^2` distribution {lean}`f` is
$`\sum_j \|P_j f\|_2^2`.
-/
private theorem hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq {u : BesovSpace H φ 0 2 2}
    {f : Lp H 2 (volume : Measure E)} (hu : u.toDistr = f) :
    HasSum (fun j ↦ ‖Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) f‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [zero_mul, Real.rpow_zero, one_mul, block_eq_fourierMultiplierCLM hu
    (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley _ volume).coeFn_toLp] using hasSum_norm_sq u

/-- Every $`L^2` function is the distribution of an element of $`B^0_{2,2}`. -/
private theorem exists_toDistr_eq (φ : ContDiffBump (0 : E)) (f : Lp H 2 (volume : Measure E)) :
    ∃ u : BesovSpace H φ 0 2 2, u.toDistr = f :=
  ⟨(Lp.memBesov_zero_two_two f φ).toBesovSpace, MemBesov.toDistr_toBesovSpace _⟩

/-- A relation between $`\|f\|_2` and the squared Besov norm holds for every element of $`B^0_{2,2}`
with $`L^2` distribution $`f` exactly when it holds between $`\|f\|_2` and $`\sum_j \|P_j f\|_2^2`
for every $`f \in L^2`. -/
private theorem forall_toDistr_eq_iff (R : ℝ → ℝ → Prop) :
    (∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → R ‖f‖ (‖u‖ ^ 2)) ↔
    ∀ f : Lp H 2 (volume : Measure E), R ‖f‖ (∑' j, ‖Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) f‖ ^ 2) := by
  refine ⟨fun h f ↦ ?_, fun h u f hu ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_toDistr_eq φ f
    simpa only [(hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).tsum_eq] using h u f hu
  · simpa only [(hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).tsum_eq] using h f

/-- *Plancherel's identity for $`B^0_{2,2}`.* If an element {lean}`u` of $`B^0_{2,2}` is the $`L^2`
function {lean}`f`, then
$`\|u\|^2 = \int \Big(\sum_j \psi_j(\xi)^2\Big) \|\mathcal{F} f(\xi)\|^2 \, d\xi`, where $`\psi_j`
are the pieces of the inhomogeneous Littlewood–Paley partition of {lean}`φ`. -/
theorem norm_sq_eq_integral_of_toDistr_eq {u : BesovSpace H φ 0 2 2}
    {f : Lp H 2 (volume : Measure E)} (hu : u.toDistr = f) :
    ‖u‖ ^ 2 = ∫ ξ, (∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) *
      ‖(𝓕 f : Lp H 2 (volume : Measure E)) ξ‖ ^ 2 :=
  (hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).unique
    (φ.hasSum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
      (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp) f)

/-- *The optimal lower constant of $`L^2 \subseteq B^0_{2,2}` is $`1/\sqrt{2}`.* If
$`r_{\mathrm{out}}(\varphi) \le 2\, r_{\mathrm{in}}(\varphi)`, then $`\|f\|_2^2 / 2 \le \|u\|^2`
whenever an element $`u` of $`B^0_{2,2}` is the $`L^2` function $`f`, and no larger constant works.
-/
theorem isGreatest_mul_norm_sq_le_norm_sq_of_toDistr_eq [Nontrivial E] [Nontrivial H]
    (hφ : φ.rOut ≤ 2 * φ.rIn) :
    IsGreatest {c : ℝ | ∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → c * ‖f‖ ^ 2 ≤ ‖u‖ ^ 2} 2⁻¹ := by
  convert φ.isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
    (F := H) hφ (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp)
    using 2
  ext c
  exact forall_toDistr_eq_iff fun a b ↦ c * a ^ 2 ≤ b

/-- *The optimal upper constant of $`L^2 \subseteq B^0_{2,2}` is $`1`.* If
$`r_{\mathrm{out}}(\varphi) \le 2\, r_{\mathrm{in}}(\varphi)`, then $`\|u\|^2 \le \|f\|_2^2`
whenever an element $`u` of $`B^0_{2,2}` is the $`L^2` function $`f`, and no smaller constant works.
-/
theorem isLeast_norm_sq_le_mul_norm_sq_of_toDistr_eq [Nontrivial H] (hφ : φ.rOut ≤ 2 * φ.rIn) :
    IsLeast {C : ℝ | ∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → ‖u‖ ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  convert φ.isLeast_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq_le_mul_norm_sq
    (F := H) hφ (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp)
    using 2
  ext C
  exact forall_toDistr_eq_iff fun a b ↦ b ≤ C * a ^ 2

end TauCeti.BesovSpace
