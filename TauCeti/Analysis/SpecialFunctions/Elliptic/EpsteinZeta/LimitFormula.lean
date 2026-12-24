/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.EpsteinZeta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
import TauCeti.NumberTheory.ModularForms.DedekindEta.LogPeriod.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker's first limit formula for a lattice

For a lattice $`\Lambda \subset \mathbb{C}` of area $`A = \operatorname{covolume}(\Lambda)`, the
real Epstein zeta function

$`E(\Lambda, s) = \sum_{0 \ne l \in \Lambda} (A / |l|^2)^s`

converges for $`s > 1` ({name}`PeriodPair.hasSum_epsteinZeta`). Kronecker's first limit formula
gives its expansion at the pole in terms of the area and of the discriminant
$`\Delta(\Lambda) = g_2^3 - 27 g_3^2` of the Weierstrass invariants of $`\Lambda`:

$`E(\Lambda, s) = \pi / (s - 1) + \pi (2 \gamma - \log (A / \pi^2) - \log |\Delta(\Lambda)| / 6) + o(1)`
as $`s \to 1^+`,

with $`\gamma` Euler's constant. Both $`E(\Lambda, s)` and the constant term only depend on the
homothety class of $`\Lambda`. Through Kronecker's formula for $`\mathbb{Z} \tau + \mathbb{Z}`
({name}`UpperHalfPlane.tendsto_epsteinZeta_sub`) this expresses the logarithmic period
$`\log (4 \pi \operatorname{Im} \tau |\eta(\tau)|^4)` through the area and the discriminant, which
is the form in which the constant term enters the Chowla–Selberg formula.

## Main results

* {forward}`UpperHalfPlane.epsteinZeta_periodPair`: for $`\Lambda = \mathbb{Z} \tau + \mathbb{Z}`,
  $`E(\Lambda, s)` is {forward_lean}`UpperHalfPlane.epsteinZeta τ`.
* {forward}`PeriodPair.tendsto_epsteinZeta_sub`: *Kronecker's first limit formula* for a lattice.
* {forward}`PeriodPair.tendsto_sub_one_mul_epsteinZeta`: the residue $`\pi` at $`s = 1`.
* {forward}`PeriodPair.hasDerivWithinAt_update_sub_one_mul_rpow_mul_epsteinZeta`: the same formula
  as a one-sided expansion: for $`k > 0`, the function equal to
  $`(s - 1) \sum_{0 \ne l \in \Lambda} (|l|^2 / (k A))^{-s} = (s - 1) k^s E(\Lambda, s)` for
  $`s \ne 1` and to $`\pi k` at $`s = 1` has right derivative
  $`\pi k (2 \gamma - \log (A / (k \pi^2)) - \log |\Delta(\Lambda)| / 6)` at $`1`.

## References

The lattice form of the formula, with the area and the discriminant, follows the source's lemma on
Kronecker's limit formula in the file src/Lib/CM/KroneckerLimit.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC). Here it is deduced
from the form for $`\mathbb{Z} \tau + \mathbb{Z}` with the Dedekind eta function, through the
expression {name}`UpperHalfPlane.logPeriod_eq_of_lattice_eq` of the logarithmic period by the area
and the discriminant.

* C. L. Siegel, _Lectures on Advanced Analytic Number Theory_, Tata Institute (1961),
  Chapter I, Theorem 1.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

/-- For the lattice $`\mathbb{Z} \tau + \mathbb{Z}`, the real Epstein zeta function of the period
pair $`(\tau, 1)` is {lean}`UpperHalfPlane.epsteinZeta τ`. -/
@[simp]
theorem epsteinZeta_periodPair (τ : ℍ) : τ.periodPair.epsteinZeta = epsteinZeta τ := by
  ext s
  rw [PeriodPair.epsteinZeta_def, epsteinZeta_def, covolume_lattice_periodPair,
    ← τ.periodPair.latticeEquivProd.symm.toEquiv.tsum_eq]
  congr 1 with p
  rw [LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply, periodPair_ω₁, periodPair_ω₂,
    mul_one]

end UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair)

/-- *Kronecker's first limit formula* for a lattice $`\Lambda` of area $`A` and discriminant
$`\Delta = g_2^3 - 27 g_3^2`: as $`s` decreases to $`1`,

$`E(\Lambda, s) = \pi / (s - 1) + \pi (2 \gamma - \log (A / \pi^2) - \log |\Delta| / 6) + o(1)`,

where $`\gamma` is Euler's constant. -/
theorem tendsto_epsteinZeta_sub :
    Tendsto (fun s : ℝ ↦ L.epsteinZeta s - π / (s - 1)) (𝓝[>] 1)
      (𝓝 (π * (2 * Real.eulerMascheroniConstant - Real.log (ZLattice.covolume L.lattice / π ^ 2) -
        Real.log ‖L.weierstrassCurve.Δ‖ / 6))) := by
  obtain ⟨c, τ, h⟩ := L.exists_lattice_eq_smul_periodPair
  have hA := ZLattice.covolume_pos L.lattice
  rw [epsteinZeta_eq_of_lattice_eq h, epsteinZeta_smul, UpperHalfPlane.epsteinZeta_periodPair]
  convert UpperHalfPlane.tendsto_epsteinZeta_sub τ using 3
  rw [UpperHalfPlane.logPeriod_eq_of_lattice_eq h, Real.log_div hA.ne' Real.pi_pos.ne',
    Real.log_div hA.ne' (by positivity), Real.log_pow]
  push_cast
  ring

/-- The residue of the real Epstein zeta function of a lattice at $`s = 1` is $`\pi`. -/
theorem tendsto_sub_one_mul_epsteinZeta :
    Tendsto (fun s : ℝ ↦ (s - 1) * L.epsteinZeta s) (𝓝[>] 1) (𝓝 π) := by
  obtain ⟨c, τ, h⟩ := L.exists_lattice_eq_smul_periodPair
  rw [epsteinZeta_eq_of_lattice_eq h, epsteinZeta_smul, UpperHalfPlane.epsteinZeta_periodPair]
  exact UpperHalfPlane.tendsto_sub_one_mul_epsteinZeta τ

/-- *Kronecker's first limit formula as a one-sided expansion.* Let $`\Lambda` be a lattice of area
$`A` and discriminant $`\Delta = g_2^3 - 27 g_3^2`, and let $`k > 0`. The function $`F` equal to
$`(s - 1) k^s E(\Lambda, s) = (s - 1) \sum_{0 \ne l \in \Lambda} (|l|^2 / (k A))^{-s}` for
$`s \ne 1` and to $`\pi k` at $`s = 1` has right derivative
$`\pi k (2 \gamma - \log (A / (k \pi^2)) - \log |\Delta| / 6)` at $`s = 1`; that is,
$`F(s) = \pi k + \pi k (2 \gamma - \log (A / (k \pi^2)) - \log |\Delta| / 6) (s - 1) + o(s - 1)` as
$`s \to 1^+`. -/
theorem hasDerivWithinAt_update_sub_one_mul_rpow_mul_epsteinZeta {k : ℝ} (hk : 0 < k) :
    HasDerivWithinAt
      (Function.update (fun s : ℝ ↦ (s - 1) * (k ^ s * L.epsteinZeta s)) 1 (π * k))
      (π * k * (2 * Real.eulerMascheroniConstant -
        Real.log (ZLattice.covolume L.lattice / (k * π ^ 2)) -
        Real.log ‖L.weierstrassCurve.Δ‖ / 6)) (Ici 1) 1 := by
  have hA := ZLattice.covolume_pos L.lattice
  -- The slope is `k ^ s (E(Λ, s) - π / (s - 1)) + π (k ^ s - k) / (s - 1)`.
  have hpow : HasDerivAt (fun s : ℝ ↦ k ^ s) (Real.log k * 1 * k ^ (1 : ℝ)) 1 :=
    (hasDerivAt_id 1).const_rpow hk
  have h_slope : Tendsto (fun s : ℝ ↦ (k ^ s - k) / (s - 1)) (𝓝[>] 1)
      (𝓝 (Real.log k * 1 * k ^ (1 : ℝ))) := by
    refine (hpow.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs ↦ ne_of_gt hs)).congr
      fun s ↦ ?_
    rw [slope_def_field, Real.rpow_one]
  have h_pow : Tendsto (fun s : ℝ ↦ k ^ s) (𝓝[>] 1) (𝓝 (k ^ (1 : ℝ))) :=
    ((Real.continuous_const_rpow hk.ne').tendsto 1).mono_left nhdsWithin_le_nhds
  have h_lim := (h_pow.mul L.tendsto_epsteinZeta_sub).add (h_slope.const_mul π)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine (h_lim.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs.ne'
    rw [slope_def_field, Function.update_of_ne hs.ne', Function.update_self]
    field_simp
    ring
  · rw [Real.rpow_one, Real.log_div hA.ne' (by positivity : π ^ 2 ≠ 0),
      Real.log_div hA.ne' (by positivity : k * π ^ 2 ≠ 0), Real.log_mul hk.ne' (by positivity)]
    congr 1
    ring

end PeriodPair
