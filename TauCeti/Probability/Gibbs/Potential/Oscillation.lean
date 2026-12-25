/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Dobrushin's coefficients of a potential with an a priori measure

Let $`\Phi` be a potential admissible for an a priori measure $`\rho` on an arbitrary measurable
spin space $`E`, on countably many sites. Dobrushin's interdependence coefficient $`c_{ij}` of its
Gibbs kernels ({name}`TauCeti.dobrushinCoeff` of {name}`TauCeti.Potential.gibbsKernelWith`) is at
most half the summed oscillations $`\delta(\Phi_B)` ({name}`TauCeti.Potential.oscENNReal`, $`\infty`
for an unbounded energy) of the energies of the sets containing both $`i` and $`j`:

$`c_{ij} \le \frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)`.

The law of the spin at $`i` under $`\gamma_{\{i\}}(\cdot \mid \omega)` is the single-site law, with
density proportional to $`\exp(-H_{\{i\}}(y \omega_{-i}))` with respect to $`\rho`. If $`\omega` and
$`\omega'` differ only at $`j`, the two energies $`H_{\{i\}}(y \omega_{-i})` and
$`H_{\{i\}}(y \omega'_{-i})` differ by at most $`\delta = \sum_{B \ni i, j} \delta(\Phi_B)` for
every $`y`, and an exponential tilt by a function of oscillation at most $`2\delta` moves the mass
of every event by at most $`\operatorname{tanh}(\delta / 2) \le \delta / 2`
({name}`TauCeti.abs_toReal_setLIntegral_exp_div_sub_le_tanh`). Only the sets containing both $`i`
and $`j` enter, so the self-potential $`\Phi_{\{i\}}` does not, and it may be unbounded.

Since $`c_{ii} = 0`, summing over $`j` counts each set $`B \ni i` once for each of its other
$`|B| - 1` sites: $`\sum_j c_{ij} \le \frac{1}{2} \sum_{B \ni i} (|B| - 1) \delta(\Phi_B)`. In
$`\mathbb{R}\ge0\infty` no summability is needed, and an unbounded self-potential contributes
$`0 \cdot \infty = 0`. This is the coefficient half of Georgii's criterion: when
$`\sup_i \sum_{B \ni i} (|B| - 1) \delta(\Phi_B) < 2`, so that the right side is uniformly below
$`1`, Dobrushin's condition $`\sup_i \sum_j c_{ij} < 1` holds.

## Main results

* {forward}`TauCeti.Potential.abs_toReal_singleSiteLaw_sub_le_tanh`: the single-site laws at $`i`
  for two boundary conditions differing only at $`j` are within
  $`\operatorname{tanh}\left(\frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)\right)` when the sum is
  finite.
* {forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le_tanh`: the sharp form
  $`c_{ij} \le \operatorname{tanh}\left(\frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)\right)` when
  the sum is finite.
* {forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le`:
  $`c_{ij} \le \frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)`.
* {forward}`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`:
  $`\sum_j c_{ij} \le \frac{1}{2} \sum_{B \ni i} (|B| - 1) \delta(\Phi_B)`.

## References

* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd ed., de Gruyter (2011),
  Proposition (8.8), pp. 143–144, and its proof.

The argument adapts the finite-spin bound of B. Braams, lean-MSSS
({url}`https://github.com/bjbraams/lean-MSSS`), file MSSS/Lattice/Gibbs/Dobrushin.lean (its bound on
the Dobrushin coefficients of the Gibbs kernel, its uniqueness theorem for Gibbs measures under the
oscillation condition), with the finite Boltzmann sums replaced by integrals against the a priori
measure. Its finite-spin case,
{name (scope := "TauCeti.Probability.Gibbs.Potential.Dobrushin")}`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`
of {module -checked}`TauCeti.Probability.Gibbs.Potential.Dobrushin`, is derived from the results
here. M. Cipollina's GibbsMeasure ({url}`https://github.com/or4nge19/GibbsMeasure`) proves a
variant, a bound on the interdependence coefficients of its Gibbs specification for a σ-finite
admissible potential; no code from that project is used.
-/

public section

noncomputable section

open MeasureTheory Set Function Real
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] {Φ : Potential I E} {ρ : Measure E}

/-- *Single-site laws under a change of the boundary at one site.* For two boundary conditions
$`\omega, \omega'` that agree off {lean}`j`, the single-site laws at {lean}`i` give every measurable
set masses within $`\operatorname{tanh}\left(\frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)\right)`,
when this sum of extended oscillations is finite.
-/
theorem abs_toReal_singleSiteLaw_sub_le_tanh (Φ : Potential I E) (ρ : Measure E) (i : I) {j : I}
    {ω ω' : I → E} (h : ∀ k, k ≠ j → ω k = ω' k)
    (hfin : ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B ≠ ∞) {A : Set E}
    (hA : MeasurableSet A) :
    |(Φ.singleSiteLaw ρ i ω A).toReal - (Φ.singleSiteLaw ρ i ω' A).toReal| ≤
      tanh ((∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal / 2) := by
  set δ := (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  -- The single-site law is the normalized Boltzmann weight.
  have hlaw (η : I → E) : Φ.singleSiteLaw ρ i η A =
      (∫⁻ y in A, ENNReal.ofReal (exp (-Φ.hamiltonian {i} (update η i y))) ∂ρ) /
        ∫⁻ y, ENNReal.ofReal (exp (-Φ.hamiltonian {i} (update η i y))) ∂ρ := by
    rw [singleSiteLaw_eq_smul, _root_.smul_apply, withDensity_apply _ hA,
      partitionFunctionWith_singleton, smul_eq_mul, ENNReal.div_eq_inv_mul]
  -- The two energies differ by at most `δ` at every spin `y`.
  have hH (y : E) : |Φ.hamiltonian {i} (update ω' i y) - Φ.hamiltonian {i} (update ω i y)| ≤ δ := by
    refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_
    rw [← tsum_not_disjoint_singleton_and_mem Φ.oscENNReal i j]
    refine Φ.ofReal_abs_hamiltonian_sub_le_tsum_oscENNReal {i} fun k hk ↦ ?_
    by_cases hki : k = i
    · simp [hki]
    · simp [update_of_ne hki, h k hk]
  rw [hlaw, hlaw]
  refine (abs_toReal_setLIntegral_exp_div_sub_le_tanh (μ := ρ)
    (f := fun y ↦ -Φ.hamiltonian {i} (update ω i y))
    (g := fun y ↦ -Φ.hamiltonian {i} (update ω' i y)) (by linarith : -δ ≤ δ)
    (ae_of_all _ fun y ↦ abs_le.1 (by simpa only [neg_sub_neg] using hH y))
    hA.nullMeasurableSet).trans_eq ?_
  congr 1
  ring

variable [Countable I] [SigmaFinite ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- *Dobrushin's coefficient of an admissible potential, sharp form*: $`c_{ij}` is at most the
hyperbolic tangent of half the summed extended oscillations of the energies of the sets
containing both {lean}`i` and {lean}`j`, when that sum is finite. -/
theorem dobrushinCoeff_gibbsKernelWith_le_tanh (hΦ : Φ.IsAdmissible ρ) (i j : I)
    (hfin : ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B ≠ ∞) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      ENNReal.ofReal
        (tanh ((∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B).toReal / 2)) := by
  refine dobrushinCoeff_le fun ω ω' hωω' A hA ↦ ENNReal.ofReal_le_ofReal ?_
  rw [gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω hA,
    gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω' hA]
  exact Φ.abs_toReal_singleSiteLaw_sub_le_tanh ρ i hωω' hfin hA

/-- *Dobrushin's coefficient of an admissible potential* (Georgii, proof of
Proposition (8.8)): $`c_{ij}` is at most half the summed extended oscillations of the energies of
the sets containing both {lean}`i` and {lean}`j`. -/
theorem dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B) / 2 := by
  set S := ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top
  calc dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j
      ≤ ENNReal.ofReal (tanh (S.toReal / 2)) :=
        dobrushinCoeff_gibbsKernelWith_le_tanh Γ hΦ i j hS
    _ ≤ ENNReal.ofReal (S.toReal / 2) :=
        ENNReal.ofReal_le_ofReal (tanh_le_self (by positivity))
    _ = S / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hS, ENNReal.ofReal_ofNat]

/-- *Dobrushin's row sums for an admissible potential*:
$`\sum_j c_{ij} \le \frac{1}{2} \sum_{B \ni i} (|B| - 1) \delta(\Phi_B)`, since $`c_{ii} = 0` and
each set $`B \ni i` contains $`|B| - 1` sites $`j \ne i`. -/
theorem tsum_dobrushinCoeff_gibbsKernelWith_le (hΦ : Φ.IsAdmissible ρ) (i : I) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernelWith Γ hΦ Λ)) i j ≤
      (∑' B : {B : Finset I // i ∈ B},
        (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B) / 2 := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simp only [mul_assoc]
  refine ENNReal.tsum_le_tsum_card_sub_one_mul (e := fun B ↦ Φ.oscENNReal B * 2⁻¹) ?_ fun j _ ↦ ?_
  · -- `c_{ii} = 0`: the single-site law at `i` does not see the spin at `i`.
    refine le_antisymm (dobrushinCoeff_le fun ω ω' h A hA ↦ ?_) bot_le
    rw [gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω hA,
      gibbsKernelWith_singleton_apply_setOf_mem Γ hΦ i ω' hA, Φ.singleSiteLaw_congr ρ i h]
    simp
  · rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    exact dobrushinCoeff_gibbsKernelWith_le Γ hΦ i j

end TauCeti.Potential
