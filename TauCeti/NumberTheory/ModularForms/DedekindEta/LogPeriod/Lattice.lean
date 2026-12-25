/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LogPeriod.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic period through the area and the discriminant

If the lattice $`\Lambda` of a period pair is $`c (\mathbb{Z} \tau + \mathbb{Z})`, the logarithmic
period $`\log (4 \pi \operatorname{Im} \tau |\eta(\tau)|^4)` of $`\mathbb{Z} \tau + \mathbb{Z}` is
$`\log (A / \pi) + \log |\Delta(\Lambda)| / 6`, where $`A` is the covolume of $`\Lambda` and
$`\Delta(\Lambda) = g_2^3 - 27 g_3^2` the discriminant of its Weierstrass curve
({forward}`UpperHalfPlane.logPeriod_eq_of_lattice_eq`).
-/

public section

open scoped Real UpperHalfPlane

namespace UpperHalfPlane

/-- *The logarithmic period through the area and the discriminant.* If the lattice of {lean}`L` is
$`c (\mathbb{Z} \tau + \mathbb{Z})`, then
$`\log (4 \pi \operatorname{Im} \tau |\eta(\tau)|^4) = \log (A / \pi) + \log |\Delta| / 6`, where
$`A` is the covolume of the lattice and $`\Delta = g_2^3 - 27 g_3^2` the discriminant of its
Weierstrass curve. -/
theorem logPeriod_eq_of_lattice_eq {L : PeriodPair} {c : ℂˣ} {τ : ℍ}
    (h : L.lattice = (c • τ.periodPair).lattice) :
    logPeriod τ = Real.log (ZLattice.covolume L.lattice / π) +
      Real.log ‖L.weierstrassCurve.Δ‖ / 6 := by
  have hA := ZLattice.covolume_pos L.lattice
  have hφ := discriminantPeterssonMetric_pos τ
  -- `‖Δ‖ A⁶` is the homothety invariant `(2 π)¹² φ(τ)` of `ℤ τ + ℤ`.
  have hΔA : ‖L.weierstrassCurve.Δ‖ * ZLattice.covolume L.lattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
    rw [PeriodPair.weierstrassCurve_eq_of_lattice_eq h, h,
      PeriodPair.norm_weierstrassCurve_Δ_smul_mul_covolume_pow,
      norm_weierstrassCurve_Δ_periodPair_mul_covolume_pow]
  have hΔ : 0 < ‖L.weierstrassCurve.Δ‖ := norm_pos_iff.mpr L.weierstrassCurve_Δ_ne_zero
  have hlog := congrArg Real.log hΔA
  rw [Real.log_mul hΔ.ne' (by positivity), Real.log_mul (by positivity) hφ.ne', Real.log_pow,
    Real.log_pow, Real.log_mul two_ne_zero Real.pi_pos.ne'] at hlog
  rw [logPeriod_eq_log_discriminantPeterssonMetric, Real.log_div hA.ne' Real.pi_pos.ne',
    Real.log_mul four_ne_zero Real.pi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast at hlog ⊢
  linarith

end UpperHalfPlane
