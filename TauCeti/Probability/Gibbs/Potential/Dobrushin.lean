/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Gibbs.Potential.Oscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# Dobrushin's condition for the specification of a potential

On the full shift over a countable site type $`I`, for an absolutely summable potential $`\Phi` over
a finite spin space, Dobrushin's interdependence coefficient $`c_{ij}` of its Gibbsian specification
is at most half the summed oscillations $`\delta(\Phi_B) = \sup |\Phi_B(\omega) - \Phi_B(\eta)|` of
the energies of the sets containing both $`i` and $`j`:
$`c_{ij} \le \frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)`
({forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`), and even
$`c_{ij} \le \tanh\left(\frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)\right)`
({forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`). Since $`c_{ii} = 0`, summing over
$`j` counts each set $`B \ni i` once for each of its other $`|B| - 1` sites
({forward}`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`), provided the weighted oscillation
series $`\sum_{B \ni i} (|B| - 1) \delta(\Phi_B)` is summable. These are the counting-measure cases
of the bounds for an arbitrary a priori measure in
{module}`TauCeti.Probability.Gibbs.Potential.Oscillation`: the finite-spin kernels are the Gibbs
kernels for the counting measure ({name}`TauCeti.Potential.gibbsKernelWith_count`), and over finite
spins every energy is bounded, so the extended oscillations there are the real ones.

For nonempty finite discrete spins and an absolutely summable potential, at high temperature this
gives existence and uniqueness of the Gibbs measure on the full shift: if the weighted sup-norm
series $`\sum_{B \ni i} (|B| - 1) \|\Phi_B\|\infty` is summable and bounded by a uniform $`b` at
every site, and $`2 |\beta| b < 1`, then $`\delta(\beta\Phi_B) \le 2 |\beta| \|\Phi_B\|_\infty`
gives $`\sum_j c_{ij} \le |\beta| b < 1`, and Dobrushin's uniqueness theorem applies to the
potential $`\beta\Phi` on the full shift
({forward}`TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`).

## Main statements

* {forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`:
  $`c_{ij} \le \tanh\left(\frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)\right)`.
* {forward}`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`:
  $`c_{ij} \le \frac{1}{2} \sum_{B \ni i, j} \delta(\Phi_B)`.
* {forward}`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`:
  $`\sum_j c_{ij} \le \frac{1}{2} \sum_{B \ni i} (|B| - 1) \delta(\Phi_B)`, assuming the weighted
  oscillation series is summable at $`i`.
* {forward}`TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`: uniqueness of the Gibbs
  measure on the full shift for nonempty finite discrete spins and an absolutely summable potential
  $`\Phi`, when the weighted sup-norm series is summable at every site, each sum is at most a
  uniform real bound $`b`, and $`2 |\beta| b < 1`.

## References

* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd ed., de Gruyter (2011),
  Proposition (8.8) and Example (8.13).
* S. Friedli and Y. Velenik, _Statistical Mechanics of Lattice Systems_, Cambridge University
  Press (2017), Section 6.5.

The single-site estimate, now proved for an arbitrary a priori measure, is adapted from B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`), the file MSSS/Lattice/Gibbs/Dobrushin.lean
({forward (full := TauCeti.Potential.dobrushinCoeff_gibbsKernel_le)}`dobrushinCoeff_gibbsKernel_le`,
the source's lemma on summed neighbor oscillations, the source's lemma that the Gibbs set is a
subsingleton under an oscillation bound), with the log-odds estimate replaced by the Lipschitz bound
of the sigmoid.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

namespace Potential

variable {I S : Type*} {Φ : Potential I S}

/-- Over finite spins the extended oscillations of the sets containing {lean}`i` and {lean}`j` sum
to the real sum of their oscillations, which converges. -/
private theorem tsum_oscENNReal_eq_ofReal_tsum_osc [Finite S] (hΦ : Φ.IsAbsSummable) (i j : I) :
    ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B =
      ENNReal.ofReal (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B) := by
  have hs : Summable fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ Φ.osc B :=
    (((Φ.isAbsSummable_iff.1 hΦ i).comp_injective (Set.inclusion_injective
      (s := {B : Finset I | i ∈ B ∧ j ∈ B}) (t := {B : Finset I | i ∈ B})
        fun _ hB ↦ hB.1)).mul_left 2).of_nonneg_of_le (fun _ ↦ Φ.osc_nonneg _)
      fun B ↦ Φ.osc_le_two_mul_supNorm B
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Φ.osc_nonneg _) hs]
  exact tsum_congr fun B ↦ Φ.oscENNReal_eq_ofReal_osc (Φ.bddAbove_range_abs_apply B)

section Dobrushin

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- *Dobrushin's coefficient of the specification of a potential on the full shift, sharp
form*: $`c_{ij}` is at most the hyperbolic tangent of half the summed oscillations of the energies
of the sets containing both {lean}`i` and {lean}`j`. This is the counting-measure case of
{name}`TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le_tanh`. -/
theorem dobrushinCoeff_gibbsKernel_le_tanh (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal (Real.tanh ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B)) := by
  classical
  have h := dobrushinCoeff_gibbsKernelWith_le_tanh Γ hΦ.isAdmissible_count i j
    (by rw [tsum_oscENNReal_eq_ofReal_tsum_osc hΦ]; exact ENNReal.ofReal_ne_top)
  simp only [gibbsKernelWith_count Γ hΦ, tsum_oscENNReal_eq_ofReal_tsum_osc hΦ,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Φ.osc_nonneg _)] at h
  rwa [one_div_mul_eq_div]

/-- *Dobrushin's coefficient of the specification of a potential on the full shift*: $`c_{ij}` is
at most half
the summed oscillations of the energies of the sets containing both {lean}`i` and {lean}`j`. -/
theorem dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B) :=
  (dobrushinCoeff_gibbsKernel_le_tanh Γ hΦ i j).trans <| ENNReal.ofReal_le_ofReal <|
    Real.tanh_le_self <| mul_nonneg (by norm_num) <| tsum_nonneg fun _ ↦ Φ.osc_nonneg _

/-- *Dobrushin's row sums for a potential on the full shift*:
$`\sum_j c_{ij} \le \frac{1}{2} \sum_{B \ni i} (|B| - 1) \delta(\Phi_B)`, since
$`c_{ii} = 0` and each set $`B \ni i` contains $`|B| - 1` sites $`j \ne i`. The weighted oscillation
series on the right is assumed summable. This is the counting-measure case of
{name}`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`. -/
theorem tsum_dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i : I)
    (hsum : Summable fun B : {B : Finset I // i ∈ B} ↦ (((B : Finset I).card : ℝ) - 1) * Φ.osc B) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal
        ((1 / 2) * ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.osc B) := by
  classical
  have h := tsum_dobrushinCoeff_gibbsKernelWith_le Γ hΦ.isAdmissible_count i
  simp only [gibbsKernelWith_count Γ hΦ] at h
  refine h.trans_eq ?_
  have hc (B : {B : Finset I // i ∈ B}) :
      (((B : Finset I).card - 1 : ℕ) : ℝ) = ((B : Finset I).card : ℝ) - 1 := by
    rw [Nat.cast_sub (Finset.one_le_card.2 ⟨i, B.property⟩), Nat.cast_one]
  -- Over finite spins every energy is bounded, so each term is real.
  have hterm (B : {B : Finset I // i ∈ B}) :
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B =
        ENNReal.ofReal ((((B : Finset I).card : ℝ) - 1) * Φ.osc B) := by
    rw [Φ.oscENNReal_eq_ofReal_osc (Φ.bddAbove_range_abs_apply _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc]
  have hnn (B : {B : Finset I // i ∈ B}) : 0 ≤ (((B : Finset I).card : ℝ) - 1) * Φ.osc B := by
    rw [← hc]
    exact mul_nonneg (Nat.cast_nonneg _) (Φ.osc_nonneg _)
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos, one_div_mul_eq_div]

end Dobrushin

section HighTemperature

variable [Finite S] [MeasurableSpace S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- *Uniqueness of the Gibbs measure at high temperature.* Let {lean}`Φ` be an absolutely summable
potential on the full shift over countably many sites with nonempty finite discrete spins. Assume
the weighted sup-norm series $`\sum_{B \ni i} (|B| - 1) \|\Phi_B\|\infty` is summable at every site,
with each sum at most a uniform real bound {lean}`b`. If $`2 |\beta| b < 1`, the potential
$`\beta\Phi` has exactly one Gibbs probability measure. -/
theorem existsUnique_isGibbs_of_highTemperature [Nonempty S] [DiscreteMeasurableSpace S]
    [DiscreteTopology S] (hΦ : Φ.IsAbsSummable) {b β : ℝ}
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)
    (hb : ∀ i : I,
      ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B ≤ b)
    (hβb : 2 * |β| * b < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ (hΦ.smul β)).IsGibbs μ := by
  classical
  have hrow (i : I) : ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ (hΦ.smul β) Λ)) i j ≤
      ENNReal.ofReal (|β| * b) := by
    have hc (B : {B : Finset I // i ∈ B}) : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 :=
      sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨i, B.property⟩))
    have hle (B : {B : Finset I // i ∈ B}) :
        (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B ≤
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) := by
      have := hc B
      have := abs_nonneg β
      calc (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B
          ≤ (((B : Finset I).card : ℝ) - 1) * (|β| * (2 * Φ.supNorm B)) := by
            rw [osc_smul]
            gcongr
            exact Φ.osc_le_two_mul_supNorm B
        _ = _ := by ring
    have hs := ((hsum i).mul_left (2 * |β|)).of_nonneg_of_le
      (fun B ↦ mul_nonneg (hc B) ((Φ.smul β).osc_nonneg B)) hle
    refine (tsum_dobrushinCoeff_gibbsKernel_le Γ (hΦ.smul β) i hs).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc (1 / 2) * ∑' B : {B : Finset I // i ∈ B},
          (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B
        ≤ (1 / 2) * ∑' B : {B : Finset I // i ∈ B},
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) := by
          exact mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle ((hsum i).mul_left _))
            (by norm_num)
      _ = |β| * ∑' B : {B : Finset I // i ∈ B},
          (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B := by
          rw [tsum_mul_left]
          ring
      _ ≤ |β| * b := by
          gcongr
          exact hb i
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (isQuasilocal_gibbsSpecification Γ (hΦ.smul β)) ?_
  simp only [gibbsSpecification_kernel]
  exact (iSup_le hrow).trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))

end HighTemperature

end Potential

end TauCeti
