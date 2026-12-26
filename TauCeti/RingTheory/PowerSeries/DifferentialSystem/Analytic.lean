/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DifferentialSystem.Basic
public import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic solutions of linear differential systems

Let $`\mathbb{k}` be a complete nontrivially normed field, such as $`\mathbb{R}`, $`\mathbb{C}` or
$`\mathbb{Q}_p`, and let a vector $`F` of formal power series over $`\mathbb{k}` solve the system
$`T F' = M F` ({name}`TauCeti.SolvesSystem` applied to $`T`, $`M`, $`F`) with polynomial $`T` and
polynomial matrix $`M`. Inside a disc on which every $`F_j` converges, the functions
$`f_j(z) = F_j(z)` satisfy the evaluated system $`T(z) f_i'(z) = \sum_j M_{ij}(z) f_j(z)`, and
wherever moreover $`T(z) \ne 0` they solve the analytic differential system $`f' = (M / T) f`. This
is how the formal system satisfied by Siegel's E- and G-functions is read as a differential equation
for their sums.

## Main results

* {forward}`TauCeti.SolvesSystem.eval_mul_evalAt_derivative`: inside the common disc of convergence,
  $`T(z) F_i'(z) = \sum_j M_{ij}(z) F_j(z)`.
* {forward}`TauCeti.SolvesSystem.hasDerivAt_evalAt`: where moreover $`T(z) \ne 0`, the function
  $`w \mapsto F_i(w)` has derivative $`T(z)^{-1} \sum_j M_{ij}(z) F_j(z)` at $`z`.

## References

* F. Beukers, _E-functions and G-functions_, lecture notes, Southwestern Center for Arithmetic
  Geometry, 2008, §2.2.
-/

public section

open Polynomial
open scoped ENNReal PowerSeries

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {ι : Type*} [Fintype ι]
  {T : 𝕜[X]} {M : Matrix ι ι 𝕜[X]} {F : ι → 𝕜⟦X⟧} {r : ℝ≥0∞} {z : 𝕜}

/-- *The evaluated system.* If {lean}`F` solves $`T F' = M F` and every $`F_j` has radius at least
{lean}`r`, then at every {lean}`z` with $`\|z\| < r` the values satisfy
$`T(z) F_i'(z) = \sum_j M_{ij}(z) F_j(z)`, where $`F_i'(z)` is the value of the formal derivative,
which is the derivative of $`w \mapsto F_i(w)` at {lean}`z` ({name}`PowerSeries.hasDerivAt_evalAt`).
-/
theorem SolvesSystem.eval_mul_evalAt_derivative (hF : SolvesSystem T M F)
    (hr : ∀ j, r ≤ (F j).radius) (hz : ‖z‖ₑ < r) (i : ι) :
    T.eval z * (d⁄dX (F i)).evalAt z = ∑ j, (M i j).eval z * (F j).evalAt z := by
  obtain ⟨R₀, -, hzR, hR₀r⟩ := ENNReal.lt_iff_exists_real_btwn.1 hz
  have hzR' : ‖z‖ < R₀ := by
    rw [← ofReal_norm] at hzR
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).1 hzR
  have hFR : ∀ j, (F j).OnOpenDisc R₀ :=
    fun j ↦ PowerSeries.onOpenDisc_iff_ofReal_le_radius.2 (hR₀r.le.trans (hr j))
  have h : ((T : 𝕜⟦X⟧) * d⁄dX (F i)).evalAt z = (∑ j, (M i j : 𝕜⟦X⟧) * F j).evalAt z := by
    rw [solvesSystem_def.1 hF i]
  rw [(PowerSeries.onOpenDisc_coe T).evalAt_mul (hFR i).derivative hzR',
    PowerSeries.OnOpenDisc.evalAt_sum _ (fun j _ ↦ (PowerSeries.onOpenDisc_coe _).mul (hFR j))
      hzR'] at h
  simpa [(PowerSeries.onOpenDisc_coe _).evalAt_mul (hFR _) hzR', PowerSeries.evalAt_coe] using h

/-- *Solutions of the analytic system.* If {lean}`F` solves $`T F' = M F` and every $`F_j` has
radius at least {lean}`r`, then at every {lean}`z` with $`\|z\| < r` and $`T(z) \ne 0` the function
$`w \mapsto F_i(w)` has derivative $`T(z)^{-1} \sum_j M_{ij}(z) F_j(z)`: the sums of the $`F_j`
solve $`f' = (M / T) f` there. -/
theorem SolvesSystem.hasDerivAt_evalAt (hF : SolvesSystem T M F) (hr : ∀ j, r ≤ (F j).radius)
    (hz : ‖z‖ₑ < r) (hT : T.eval z ≠ 0) (i : ι) :
    HasDerivAt (fun w ↦ (F i).evalAt w)
      ((T.eval z)⁻¹ * ∑ j, (M i j).eval z * (F j).evalAt z) z := by
  rw [← hF.eval_mul_evalAt_derivative hr hz i, inv_mul_cancel_left₀ hT]
  exact PowerSeries.hasDerivAt_evalAt (hz.trans_le (hr i))

end TauCeti
