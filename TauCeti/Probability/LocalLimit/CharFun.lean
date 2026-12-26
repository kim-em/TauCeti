/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.One
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic function of an integer law of maximal span one

Let $`\mu` be a probability measure on $`\mathbb{Z}` and $`\varphi` the characteristic function
({name}`MeasureTheory.charFun`) of its image under {name}`Int.cast` on the line, which has period
$`2\pi`. Then $`\mu` has maximal span one exactly when $`|\varphi(t)| < 1` for every real $`t`
that is not an integer multiple of $`2\pi`.

If $`\mu` is carried by a coset $`b + h\mathbb{Z}` with $`h \ge 2`, then
$`\varphi(2\pi/h) = \exp(2\pi i b/h)` has modulus one. Conversely, $`|\varphi(t)| = 1` forces the
phases $`t k` of the atoms $`k` of $`\mu` into a single coset $`c + 2\pi\mathbb{Z}`, so that
$`t (k - l) \in 2\pi\mathbb{Z}` for any two atoms $`k`, $`l`; when these differences generate
$`\mathbb{Z}`, $`t` itself lies in $`2\pi\mathbb{Z}`.

By continuity and compactness, the characteristic function of a law of maximal span one is then
bounded away from modulus one on every compact set of frequencies avoiding $`2\pi\mathbb{Z}`, in
particular on $`\delta \le |t| \le \pi` for $`\delta > 0`. This is the bound that controls the
contribution of the frequencies away from $`0` in the Fourier-analytic proof of the local limit
theorem for lattice laws.

## Main results

Throughout, $`\mu` is a probability measure on $`\mathbb{Z}`.

* {forward}`MeasureTheory.Measure.HasMaximalSpanOne.norm_charFun_lt_one`: a law of maximal span one
  has $`|\varphi(t)| < 1` for $`t \notin 2\pi\mathbb{Z}`.
* {forward}`MeasureTheory.Measure.hasMaximalSpanOne_iff_norm_charFun_lt_one`: maximal span one is
  equivalent to $`|\varphi(t)| < 1` for all $`t \notin 2\pi\mathbb{Z}`.
* {forward}`MeasureTheory.Measure.HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le`: on a
  compact set of frequencies avoiding $`2\pi\mathbb{Z}`, $`|\varphi|` is at most some $`\eta < 1`;
  {forward}`MeasureTheory.Measure.HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le_of_le_abs`:
  in particular, for $`\delta > 0` there is $`\eta < 1` with $`|\varphi(t)| \le \eta` whenever
  $`\delta \le |t| \le \pi`.

## References

* R. Durrett, _Probability: Theory and Examples_, fifth edition, §3.5, Theorem 3.5.2 and the
  proof of Theorem 3.5.3.
-/

public section

open Complex Real

open scoped Pointwise

namespace MeasureTheory.Measure

variable {μ : Measure ℤ} [IsProbabilityMeasure μ]

/-- The characteristic function of a law of maximal span one on $`\mathbb{Z}` has modulus less than
one at every frequency that is not an integer multiple of $`2\pi`. -/
theorem HasMaximalSpanOne.norm_charFun_lt_one (hμ : μ.HasMaximalSpanOne) {t : ℝ}
    (ht : ∀ j : ℤ, t ≠ j * (2 * π)) : ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  refine (norm_charFun_le_one t).lt_of_ne fun h1 ↦ ?_
  obtain ⟨c, hc⟩ := (norm_charFun_eq_one_iff t).1 h1
  have hatom : ∀ k : ℤ, μ {k} ≠ 0 → ∃ n : ℤ, k * t = c + n * (2 * π) := by
    refine ae_iff_of_countable.1 ((ae_of_ae_map (measurable_of_countable _).aemeasurable hc).mono
      fun k hk ↦ ?_)
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm t] using hk
  -- The integers `d` with `d t ∈ 2πℤ` form a subgroup containing the differences of atoms.
  let G : AddSubgroup ℤ := (AddSubgroup.zmultiples (2 * π)).comap
    ((AddMonoidHom.mulRight t).comp (Int.castAddHom ℝ))
  have hG : ∀ d : ℤ, d ∈ G ↔ ∃ j : ℤ, j * (2 * π) = d * t := by
    simp [G, AddSubgroup.mem_zmultiples_iff]
  have hle : AddSubgroup.closure ({k : ℤ | μ {k} ≠ 0} - {k : ℤ | μ {k} ≠ 0}) ≤ G := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, hk, l, hl, rfl⟩
    obtain ⟨n, hn⟩ := hatom k hk
    obtain ⟨m, hm⟩ := hatom l hl
    exact (hG _).2 ⟨n - m, by push_cast; linarith⟩
  rw [hasMaximalSpanOne_iff_closure_sub_eq_top.1 hμ, top_le_iff] at hle
  obtain ⟨j, hj⟩ := (hG 1).1 (hle ▸ AddSubgroup.mem_top 1)
  exact ht j (by simpa using hj.symm)

/-- A probability measure on $`\mathbb{Z}` has maximal span one if and only if the characteristic
function of its image on the line has modulus less than one at every frequency that is not an
integer multiple of $`2\pi`. -/
theorem hasMaximalSpanOne_iff_norm_charFun_lt_one :
    μ.HasMaximalSpanOne ↔
      ∀ t : ℝ, (∀ j : ℤ, t ≠ j * (2 * π)) → ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  refine ⟨fun hμ _ ↦ hμ.norm_charFun_lt_one, fun h ↦ hasMaximalSpanOne_iff.2 fun b n hn hnull ↦ ?_⟩
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- A law carried by `b + nℤ` has phases `2π k/n` in the coset `2π b/n + 2πℤ`.
  have hae : ∀ᵐ k ∂μ, (n : ℤ) ∣ k - b := ae_iff.2 hnull
  have hone : ‖charFun (μ.map (Int.cast : ℤ → ℝ)) (2 * π / n)‖ = 1 := by
    refine (norm_charFun_eq_one_iff _).2 ⟨2 * π / n * b, ?_⟩
    rw [ae_map_iff (measurable_of_countable _).aemeasurable ?_]
    · refine hae.mono fun k ⟨m, hm⟩ ↦ ⟨m, ?_⟩
      have hk : (k : ℝ) = b + n * m := by exact_mod_cast (by omega : k = b + n * m)
      simp only [RCLike.inner_apply, conj_trivial, hk]
      field_simp
    · simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun _ ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop)
  refine (h (2 * π / n) fun j hj ↦ ?_).ne hone
  -- `2π/n` is not a multiple of `2π`, since `0 < 1/n < 1`.
  rw [div_eq_iff hn₀] at hj
  have hjn : (j * n : ℝ) * (2 * π) = 1 * (2 * π) := by linear_combination -hj
  have hjn' : j * (n : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' hjn
  rcases le_or_gt j 0 with hj₀ | hj₀ <;>
    nlinarith [show (2 : ℤ) ≤ n by exact_mod_cast hn]

/-- The characteristic function of a law of maximal span one on $`\mathbb{Z}` is bounded away from
modulus one on every compact set of frequencies containing no integer multiple of $`2\pi`. -/
theorem HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le (hμ : μ.HasMaximalSpanOne)
    {K : Set ℝ} (hK : IsCompact K) (hK₀ : ∀ t ∈ K, ∀ j : ℤ, t ≠ j * (2 * π)) :
    ∃ η < 1, ∀ t ∈ K, ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  exact hK.exists_forall_le' (α := ℝᵒᵈ) (by fun_prop)
    fun t ht ↦ hμ.norm_charFun_lt_one (hK₀ t ht)

/-- The characteristic function of a law of maximal span one on $`\mathbb{Z}` is bounded away from
modulus one on $`\delta \le |t| \le \pi`, for every $`\delta > 0`. -/
theorem HasMaximalSpanOne.exists_lt_one_forall_norm_charFun_le_of_le_abs
    (hμ : μ.HasMaximalSpanOne) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ t : ℝ, δ ≤ |t| → |t| ≤ π → ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ ≤ η := by
  have hK : IsCompact {t : ℝ | δ ≤ |t| ∧ |t| ≤ π} := by
    convert (isCompact_closedBall (0 : ℝ) π).diff (Metric.isOpen_ball (x := 0) (ε := δ)) using 1
    ext t
    simp [Real.norm_eq_abs, and_comm]
  obtain ⟨η, hη, hle⟩ := hμ.exists_lt_one_forall_norm_charFun_le hK fun t ⟨hδt, htπ⟩ j hj ↦ by
    -- A nonzero multiple of `2π` has modulus at least `2π > π`.
    subst hj
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [Int.cast_zero, zero_mul, abs_zero] at hδt
      linarith
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    rw [abs_mul, abs_of_pos two_pi_pos] at htπ
    nlinarith [pi_pos]
  exact ⟨η, hη, fun t h₁ h₂ ↦ hle t ⟨h₁, h₂⟩⟩

end MeasureTheory.Measure
