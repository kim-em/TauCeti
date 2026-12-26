/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dyadic martingales of integrable functions need not have integrable maximal function

For a generating filtration and $`1 \le p < \infty`, the martingale Hardy space $`H^p` consists of
the terminal values $`f \in L^p` whose maximal function $`f^\star = \sup_n \|E_n f\|` also lies in
$`L^p`. For $`1 < p < \infty`, Doob's inequality makes $`H^p` equal to $`L^p`. This file shows that
at $`p = 1` the inclusion $`H^1 \subseteq L^1` is strict, already for the dyadic filtration of the
unit interval and with values in any nonzero real Banach space.

The proof bounds $`\int f^\star` from below by the norms of the integrals of $`f` over the cells
$`[0, 2^{-k})`. At step $`2^k` of {name}`TauCeti.unitInterval.dyadicFiltration` the cell
$`[0, 2^{-k})` is an atom, so on it $`E_{2^k} f` is the average of $`f` over that cell. Its right
halves $`[2^{-k-1}, 2^{-k})` are pairwise disjoint and have half its measure. Summing over $`k`
gives

$`\sum_k \left\|\int_{[0, 2^{-k})} f\right\| \le 2 \int f^\star`

({forward}`TauCeti.unitInterval.tsum_enorm_setIntegral_dyadicCell_two_pow_le`). The nonnegative
function $`\sum_m 2^{-m} \left|[0, 2^{-2^m})\right|^{-1} \mathbb{1}_{[0, 2^{-2^m})}` has integral
$`\sum_m 2^{-m} = 2`. Each of its summands contributes $`2^{-m}` to the integral over each of the
$`2^m + 1` cells $`[0, 2^{-k})` with $`k \le 2^m`. So the left side above is infinite, and so is
$`\int f^\star`.

## Main results

* {forward}`TauCeti.unitInterval.tsum_enorm_setIntegral_dyadicCell_two_pow_le`: the integral of the
  dyadic maximal function bounds the integrals over the cells $`[0, 2^{-k})`.
* {forward}`TauCeti.unitInterval.exists_integrable_lintegral_iSup_enorm_condExp_eq_top`: an
  integrable function whose dyadic martingale has non-integrable maximal function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales and
  Littlewood–Paley Theory*, Springer, 2016, §3.5.a, p. 222.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- *The dyadic maximal function controls the integrals over the cells $`[0, 2^{-k})`.* For an
integrable {lean}`f` on the unit interval, the integrals of {lean}`f` over the cells $`[0, 2^{-k})`
satisfy $`\sum_k \left\|\int_{[0, 2^{-k})} f\right\| \le 2 \int \sup_n \|E_n f\|`, where $`E_n` is
conditioning on the dyadic filtration. -/
theorem tsum_enorm_setIntegral_dyadicCell_two_pow_le {f : I → E} (hf : Integrable f) :
    ∑' k, ‖∫ x in dyadicCell (2 ^ k), f x‖ₑ ≤
      2 * ∫⁻ x, ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ := by
  set J : ℕ → Set I := fun k => dyadicCell (2 * 2 ^ k + 1)
  set a : ℕ → ℝ≥0∞ := fun k => ‖⨍ x in dyadicCell (2 ^ k), f x‖ₑ
  -- On the right half `J k` of `[0, 2⁻ᵏ)`, the maximal function is at least the norm of the
  -- average of `f` over `[0, 2⁻ᵏ)`, which is the value of `E_{2ᵏ} f` there.
  have hpt (k : ℕ) : ∀ᵐ x ∂volume.restrict (J k),
      a k ≤ ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ := by
    have hmem : 2 ^ k ∈ Ico (2 ^ k) (2 * 2 ^ k) :=
      ⟨le_rfl, by have := Nat.two_pow_pos k; omega⟩
    filter_upwards [ae_restrict_of_ae (condExp_dyadicFiltration_ae_eq (2 ^ k) hf),
      ae_restrict_mem (measurableSet_dyadicCell _)] with x hx hxJ
    refine le_trans (le_of_eq ?_) (le_iSup (fun n => ‖volume[f | dyadicFiltration n] x‖ₑ) (2 ^ k))
    rw [hx, (dyadicAtom_eq_iff hmem).2
      (mem_dyadicCell_of_mem_two_mul_add (Nat.two_pow_pos k) one_lt_two hxJ)]
  -- The right half `J k` has half the measure of `[0, 2⁻ᵏ)`.
  have hhalf (k : ℕ) : ‖∫ x in dyadicCell (2 ^ k), f x‖ₑ = 2 * (a k * volume (J k)) := by
    rw [← measure_smul_setAverage f (measure_ne_top _ _),
      volume_dyadicCell_two_mul_add (Nat.two_pow_pos k) one_lt_two, mul_left_comm,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp [a, Measure.real, eNorm_smul, mul_comm]
  calc ∑' k, ‖∫ x in dyadicCell (2 ^ k), f x‖ₑ = 2 * ∑' k, ∫⁻ _ in J k, a k := by
        simp_rw [setLIntegral_const, hhalf, ENNReal.tsum_mul_left]
    _ ≤ 2 * ∑' k, ∫⁻ x in J k, ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ := by
        exact mul_le_mul_right (tsum_le_tsum fun k => lintegral_mono_ae (hpt k)) 2
    _ = 2 * ∫⁻ x in ⋃ k, J k, ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ := by
        rw [lintegral_iUnion (fun k => measurableSet_dyadicCell _)
          pairwise_disjoint_dyadicCell_two_mul_two_pow_add_one]
    _ ≤ 2 * ∫⁻ x, ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ := by
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) 2

/-- A nonnegative function on the unit interval with finite integral whose integrals over the cells
$`[0, 2^{-k})` have infinite sum: $`F = \sum_m 2^{-m} \left|C(2^m)\right|^{-1} \mathbb{1}_{C(2^m)}`,
where $`C k = [0, 2^{-k})`. -/
private theorem exists_lintegral_ne_top_tsum_setLIntegral_dyadicCell_two_pow_eq_top :
    ∃ F : I → ℝ≥0∞, Measurable F ∧ ∫⁻ x, F x ≠ ∞ ∧
      ∑' k, ∫⁻ x in dyadicCell (2 ^ k), F x = ∞ := by
  set C : ℕ → Set I := fun k => dyadicCell (2 ^ k)
  have hCm (k : ℕ) : MeasurableSet (C k) := measurableSet_dyadicCell _
  have hC0 (k : ℕ) : volume (C k) ≠ 0 := volume_dyadicCell_ne_zero (Nat.two_pow_pos k)
  set F : I → ℝ≥0∞ := fun x =>
    ∑' m : ℕ, (C (2 ^ m)).indicator (fun _ => 2⁻¹ ^ m * (volume (C (2 ^ m)))⁻¹) x
  have hsetF (k : ℕ) : ∫⁻ x in C k, F x =
      ∑' m : ℕ, 2⁻¹ ^ m * (volume (C (2 ^ m)))⁻¹ * volume (C (2 ^ m) ∩ C k) := by
    rw [lintegral_tsum fun m => (measurable_const.indicator (hCm _)).aemeasurable]
    exact tsum_congr fun m => by
      rw [lintegral_indicator_const (hCm _), Measure.restrict_apply (hCm _)]
  -- For `k ≤ 2ᵐ` the cell `C (2ᵐ)` lies in `C k`, so its summand contributes `2⁻ᵐ` over `C k`.
  have hmass (k m : ℕ) (hkm : k ≤ 2 ^ m) :
      2⁻¹ ^ m * (volume (C (2 ^ m)))⁻¹ * volume (C (2 ^ m) ∩ C k) = 2⁻¹ ^ m := by
    rw [inter_eq_left.2 (antitone_dyadicCell_two_pow hkm), mul_assoc,
      ENNReal.inv_mul_cancel (hC0 _) (measure_ne_top _ _), mul_one]
  refine ⟨F, Measurable.tsum fun m => measurable_const.indicator (hCm _), ?_, ?_⟩
  · -- `F` has integral `∑ₘ 2⁻ᵐ = 2`.
    have h := hsetF 0
    rw [tsum_congr fun m => hmass 0 m (Nat.zero_le _), ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv] at h
    simp only [C, pow_zero, dyadicCell_one, Measure.restrict_univ] at h
    rw [h]
    exact ENNReal.ofNat_ne_top
  have hlow (k m : ℕ) : (if k ≤ 2 ^ m then (2⁻¹ : ℝ≥0∞) ^ m else 0) ≤
      2⁻¹ ^ m * (volume (C (2 ^ m)))⁻¹ * volume (C (2 ^ m) ∩ C k) := by
    split_ifs with hkm
    · exact (hmass k m hkm).ge
    · exact zero_le
  -- Summing first over the `2ᵐ` cells `C k` with `k < 2ᵐ` gives `1` for each `m`.
  refine eq_top_iff.2 (le_trans ?_ (tsum_le_tsum fun k => (hsetF k).symm ▸
    tsum_le_tsum (hlow k)))
  rw [tsum_comm, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
  refine tsum_le_tsum fun m => le_trans ?_ (sum_le_tsum (Finset.range (2 ^ m)))
  rw [Finset.sum_congr rfl fun k hk =>
      ite_eq_left_iff.2 fun h => absurd (Finset.mem_range.1 hk).le h]
  simp [← mul_pow, ENNReal.mul_inv_cancel]

/-- *$`H^1` is strictly smaller than $`L^1`.* In every nonzero real Banach space {lean}`E` there is
an integrable $`f : I \to E` whose dyadic martingale $`E_n f` has non-integrable maximal function
$`\sup_n \|E_n f\|`. -/
theorem exists_integrable_lintegral_iSup_enorm_condExp_eq_top [Nontrivial E] :
    ∃ f : I → E, Integrable f ∧ ∫⁻ x, ⨆ n, ‖volume[f | dyadicFiltration n] x‖ₑ = ∞ := by
  obtain ⟨F, hFm, hFint, hsum⟩ :=
    exists_lintegral_ne_top_tsum_setLIntegral_dyadicCell_two_pow_eq_top
  -- Take `f = F • v` for a unit vector `v`; its integral over `[0, 2⁻ᵏ)` has norm `∫_{[0, 2⁻ᵏ)} F`.
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hint : Integrable fun x => (F x).toReal • v :=
    (integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFint).smul_const v
  refine ⟨_, hint, ?_⟩
  have hF_lt := ae_lt_top hFm hFint
  have hcell (s : Set I) : ‖∫ x in s, (F x).toReal • v‖ₑ = ∫⁻ x in s, F x := by
    rw [integral_smul_const, integral_toReal hFm.aemeasurable.restrict (ae_restrict_of_ae hF_lt)]
    simp [eNorm_smul, ← ofReal_norm v, hv,
      ne_top_of_le_ne_top hFint (setLIntegral_le_lintegral _ _)]
  simpa [hcell, hsum, ENNReal.mul_eq_top] using tsum_enorm_setIntegral_dyadicCell_two_pow_le hint

end TauCeti.unitInterval
