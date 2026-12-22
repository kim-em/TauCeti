/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Determinant
public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Asymptotics.Sum.Divergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Three-term recurrences, Casoratians, and reduction-of-order convergence of continued fractions

Let $`a, b : \mathbb{N} \to K` be 1-indexed coefficient sequences, and let
{forward_lean (ns := TauCeti)}`contFrac a b`, a {name}`GenContFract` over $`K`, be the continued
fraction $`a_1 / (b_1 + a_2 / (b_2 + \cdots))` with head $`0` and $`(n + 1)`-st partial numerator
and denominator $`(a(n + 1), b(n + 1))`. Its continuant sequences $`n \mapsto A_{n-1}`, given by
{forward_lean (ns := TauCeti)}`fun n => ((contFrac a b).contsAux n).a` and $`n \mapsto B_{n-1}`,
given by {forward_lean (ns := TauCeti)}`fun n => ((contFrac a b).contsAux n).b` form the basis of
solutions of the three-term recurrence $`y(n + 1) = b_n y(n) + a_n y(n - 1)` ($`n \ge 1`) with
initial values $`(1, 0)` and $`(0, 1)`.

Following Gautschi (1967, §1), every solution $`f` is the linear combination
$`f(n) = A_{n-1} f(0) + B_{n-1} f(1)`, so Mathlib's determinant formula
{name}`GenContFract.determinant` yields the Casoratian identity
$`f(m) u(m + 1) - f(m + 1) u(m) = (-1)^m (a_1 \cdots a_m) (f(0) u(1) - f(1) u(0))` for any pair of
recurrence solutions $`f` and $`u`. Dividing it by $`f(m) f(m + 1)` and summing telescopes
$`u(n) / f(n)` for any solution $`u`, on a range where $`f` does not vanish. Over a topological
field, when $`f(0) \ne 0`, the denominators $`B_n` are eventually nonzero and
$`f(n + 1) / B_n \to 0`, the convergents $`A_n / B_n` tend to $`-f(1) / f(0)`. Over a normed field
the second condition follows when $`f` is eventually nonzero and the reduction-of-order partial sums
$`\sum_{m = N}^{n - 1} (-1)^m (a_1 \cdots a_m) / (f(m) f(m + 1))` diverge in norm, since then
$`\|B_n / f(n + 1)\| \to \infty`. If some partial numerator $`a_N` ($`N \ge 1`) vanishes, the
continued fraction terminates: every convergent of index $`n \ge N - 1` with $`B_n \ne 0` equals the
one of index $`N - 1`. Minimal solutions, the converse direction and Pincherle's theorem are in
{module -checked}`TauCeti.Algebra.ContinuedFractions.Pincherle`.

## Main definitions

* {forward}`TauCeti.contFrac` $`a` $`b` — the {forward_lean}`GenContFract K` with head $`0` and
  1-indexed partial numerators $`a` and partial denominators $`b`.

## Main results

* {forward}`TauCeti.eq_contsAux_of_recurrence` — any solution $`f` of
  $`f(n + 1) = b_n f(n) + a_n f(n - 1)` ($`n \ge 1`) satisfies
  $`f(n) = A_{n-1} f(0) + B_{n-1} f(1)`.
* {forward}`TauCeti.contFrac_contsAux_det` —
  $`A_{m-1} B_m - B_{m-1} A_m = (-1)^m \prod_{j = 1}^m a_j`.
* {forward}`TauCeti.contFrac_convs_eq_zero_of_partDen_eq_zero` — if all partial denominators vanish,
  every convergent is $`0`.
* {forward}`TauCeti.contFrac_convs_stable_of_partNum_eq_zero` — if $`a_N = 0` with $`N \ge 1`, the
  convergent of any index $`n \ge N - 1` with $`B_n \ne 0` equals the one of index $`N - 1`.
* {forward}`TauCeti.casoratian_of_recurrence`, {forward}`TauCeti.casoratian_contFrac_contsAux_b` —
  the Casoratian identities for general solutions and against the denominator continuants.
* {forward}`TauCeti.IsRecurrenceSolution.div_sub_div_eq_mul_sum` — the reduction-of-order
  telescoping sum for $`u(n) / f(n)`, for two solutions $`f` and $`u` with $`f` nonzero on the
  summation range.
* {forward}`TauCeti.IsRecurrenceSolution.tendsto_norm_div_atTop`,
  {forward}`TauCeti.tendsto_norm_contFrac_dens_div_atTop` — for $`f` eventually nonzero, divergence
  of $`\|u(n) / f(n)\|` (Casoratian of $`u` against $`f` nonzero), and of $`\|B_n / f(n + 1)\|`
  ($`f(0) \ne 0`), from norm divergence of the reduction-of-order partial sums.
* {forward}`TauCeti.tendsto_convs_contFrac_of_tendsto_div_dens`,
  {forward}`TauCeti.tendsto_convs_contFrac_of_tendsto_norm_sum` — for $`f(0) \ne 0`, convergence of
  {forward_lean (ns := TauCeti)}`(contFrac a b).convs` to $`-f(1) / f(0)` over a topological field
  from eventually nonzero $`B_n` and $`f(n + 1) / B_n \to 0`, and over a normed field, for $`f`
  eventually nonzero, from norm divergence of the reduction-of-order partial sums.

## References

* W. Gautschi, _Computational aspects of three-term recurrence relations_, SIAM Rev. 9 (1967),
  24–82, §1.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

/-! ### The continued fraction $`a_1 / (b_1 + a_2 / (b_2 + \cdots))` -/

section Zero

variable {K : Type*} [Zero K]

/-- The generalized continued fraction $`a_1 / (b_1 + a_2 / (b_2 + \cdots))` with head $`0` and
1-indexed partial numerators $`a(n + 1)` and partial denominators $`b(n + 1)`. -/
def contFrac (a b : ℕ → K) : GenContFract K :=
  ⟨0, Stream'.Seq.ofStream fun n => ⟨a (n + 1), b (n + 1)⟩⟩

/-- Unfolding {name}`contFrac` to its head $`0` and stream of 1-indexed numerator-denominator pairs.
-/
theorem contFrac_def (a b : ℕ → K) :
    contFrac a b = ⟨0, Stream'.Seq.ofStream fun n => ⟨a (n + 1), b (n + 1)⟩⟩ := (rfl)

/-- The head term of {lean}`contFrac a b` is $`0`. -/
@[simp]
theorem contFrac_h (a b : ℕ → K) : (contFrac a b).h = 0 := (rfl)

/-- The {lean}`n`-th 0-indexed pair of {lean}`contFrac a b` consists of {lean}`a (n + 1)` and
{lean}`b (n + 1)`. -/
@[simp]
theorem contFrac_s_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).s.get? n = some ⟨a (n + 1), b (n + 1)⟩ := (rfl)

/-- The {lean}`n`-th 0-indexed partial numerator of {lean}`contFrac a b` is {lean}`a (n + 1)`. -/
@[simp]
theorem contFrac_partNums_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).partNums.get? n = some (a (n + 1)) := by
  simp [GenContFract.partNums]

/-- The {lean}`n`-th 0-indexed partial denominator of {lean}`contFrac a b` is {lean}`b (n + 1)`. -/
@[simp]
theorem contFrac_partDens_get? (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).partDens.get? n = some (b (n + 1)) := by
  simp [GenContFract.partDens]

/-- The infinite continued fraction {lean}`contFrac a b` never terminates in {name}`Stream'.Seq`. -/
@[simp]
theorem not_terminatedAt_contFrac (a b : ℕ → K) (n : ℕ) :
    ¬(contFrac a b).TerminatedAt n := by
  simp [GenContFract.terminatedAt_iff_s_none]

/-- {lean}`contFrac a b` depends only on the values of {lean}`a` and {lean}`b` at positive indices
$`n \ge 1`. -/
theorem contFrac_congr {a a' b b' : ℕ → K} (ha : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n = a' n)
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b n = b' n) : contFrac a b = contFrac a' b' := by
  ext
  · simp
  · simp [ha (Nat.succ_pos _), hb (Nat.succ_pos _)]

end Zero

/-! ### Continuant recurrences and the linear-combination formula -/

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The numerator continuants $`n \mapsto A_{n-1}`, given by
{forward_lean (ns := TauCeti)}`fun n => ((contFrac a b).contsAux n).a` solve the three-term
recurrence $`y(n + 1) = b_n y(n) + a_n y(n - 1)` for $`n \ge 1`; their initial values are $`(1, 0)`.
-/
theorem contFrac_contsAux_a_recurrence (a b : ℕ → K) :
    IsRecurrenceSolution a b fun n => ((contFrac a b).contsAux n).a := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  have h3 : m + 1 - 1 = m := by omega
  rw [h1, h2, h3, GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl]

/-- The denominator continuants $`n \mapsto B_{n-1}`, given by
{forward_lean (ns := TauCeti)}`fun n => ((contFrac a b).contsAux n).b` solve the three-term
recurrence $`y(n + 1) = b_n y(n) + a_n y(n - 1)` for $`n \ge 1`; their initial values are $`(0, 1)`.
-/
theorem contFrac_contsAux_b_recurrence (a b : ℕ → K) :
    IsRecurrenceSolution a b fun n => ((contFrac a b).contsAux n).b := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  have h3 : m + 1 - 1 = m := by omega
  rw [h1, h2, h3, GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl]

/-- The {lean}`n`-th numerator $`A_n` of {lean}`contFrac a b` is the numerator continuant
{lean}`((contFrac a b).contsAux (n + 1)).a`. -/
theorem contFrac_nums_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).nums n = ((contFrac a b).contsAux (n + 1)).a := by
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]

/-- The {lean}`n`-th denominator $`B_n` of {lean}`contFrac a b` is the denominator continuant
{lean}`((contFrac a b).contsAux (n + 1)).b`. -/
theorem contFrac_dens_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).dens n = ((contFrac a b).contsAux (n + 1)).b := by
  rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]

/-- The {lean}`n`-th convergent of {lean}`contFrac a b` is the ratio of the continuants at $`n + 1`.
-/
theorem contFrac_convs_eq (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).convs n =
      ((contFrac a b).contsAux (n + 1)).a / ((contFrac a b).contsAux (n + 1)).b := by
  rw [GenContFract.conv_eq_num_div_den, contFrac_nums_eq, contFrac_dens_eq]

/-- Every solution {lean}`f` of $`f(n + 1) = b_n f(n) + a_n f(n - 1)` ($`n \ge 1`) is the linear
combination $`A_{n-1} f(0) + B_{n-1} f(1)` of the continuants of {lean}`contFrac a b`. -/
theorem eq_contsAux_of_recurrence {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f n = ((contFrac a b).contsAux n).a * f 0 + ((contFrac a b).contsAux n).b * f 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have hm2 : m + 2 = (m + 1) + 1 := by omega
    have hm1 : m + 1 - 1 = m := by omega
    rw [GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl, hm2,
      hf.eq (Nat.succ_pos m), hm1, ih1, ih0]
    simp only [Nat.succ_eq_add_one, mul_add, add_mul, mul_assoc]
    abel

/-- If all partial denominators $`b_n` ($`n \ge 1`) vanish, every convergent of {lean}`contFrac a b`
is $`0`: at each index one of the continuants $`A_n`, $`B_n` vanishes. -/
theorem contFrac_convs_eq_zero_of_partDen_eq_zero {a b : ℕ → K}
    (hb : ∀ ⦃n : ℕ⦄, 1 ≤ n → b n = 0) (n : ℕ) : (contFrac a b).convs n = 0 := by
  have key (m : ℕ) : ((contFrac a b).contsAux m).a = 0 ∨ ((contFrac a b).contsAux m).b = 0 := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih0 _ =>
      rw [GenContFract.contsAux_recurrence (contFrac_s_get? a b m) rfl rfl,
        hb (Nat.le_add_left 1 m), zero_mul, zero_add, zero_mul, zero_add]
      rcases ih0 with h | h <;> simp [h]
  rw [contFrac_convs_eq]
  rcases key (n + 1) with h | h <;> simp [h]

end DivisionRing

/-! ### Determinant, Casoratian, termination, and reduction-of-order telescoping -/

section Field

variable {K : Type*} [Field K]

/-- Determinant identity for the continuants of {lean}`contFrac a b`:
$`A_{m-1} B_m - B_{m-1} A_m = (-1)^m \prod_{j = 1}^m a_j`. -/
theorem contFrac_contsAux_det (a b : ℕ → K) (m : ℕ) :
    ((contFrac a b).contsAux m).a * ((contFrac a b).contsAux (m + 1)).b -
        ((contFrac a b).contsAux m).b * ((contFrac a b).contsAux (m + 1)).a =
      (-1) ^ m * ∏ j ∈ Icc 1 m, a j := by
  rcases m with _ | k
  · simp
  · have hIcc : Icc 1 (k + 1) = Ico 1 (k + 1 + 1) := by
      ext
      simp only [mem_Icc, mem_Ico]
      omega
    have hshift : (∏ j ∈ Ico 1 (k + 1 + 1), a j) = ∏ i ∈ range (k + 1), a (i + 1) := by
      have h := prod_Ico_eq_prod_range a 1 (k + 1 + 1)
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub] at h
      exact h.trans (prod_congr rfl fun i _ => congr_arg a (Nat.add_comm 1 i))
    simp only [← GenContFract.nth_cont_eq_succ_nth_contAux, ← GenContFract.num_eq_conts_a,
      ← GenContFract.den_eq_conts_b]
    rw [(contFrac a b).determinant, hIcc, hshift]
    simp [prod_neg]

/-- *Termination.* If $`a_N = 0` for some $`N \ge 1`, then for $`n \ge N - 1` the convergent of
index {lean}`n` with $`B_n \ne 0` equals the one of index $`N - 1`: from index $`N - 1` on, the
continuant pairs $`(A_n, B_n)` are multiples of $`(A_{N - 1}, B_{N - 1})`. -/
theorem contFrac_convs_stable_of_partNum_eq_zero {a b : ℕ → K} {N : ℕ} (hN : 1 ≤ N)
    (haN : a N = 0) {n : ℕ} (hn : N - 1 ≤ n) (hBn : (contFrac a b).dens n ≠ 0) :
    (contFrac a b).convs n = (contFrac a b).convs (N - 1) := by
  set A : ℕ → K := fun k => ((contFrac a b).contsAux k).a
  set B : ℕ → K := fun k => ((contFrac a b).contsAux k).b
  have hAr : IsRecurrenceSolution a b A := contFrac_contsAux_a_recurrence a b
  have hBr : IsRecurrenceSolution a b B := contFrac_contsAux_b_recurrence a b
  -- from index `N` on, the continuant pairs are multiples of the pair at index `N`
  have key (m : ℕ) : (∃ c, A (N + m) = c * A N ∧ B (N + m) = c * B N) ∧
      ∃ c, A (N + m + 1) = c * A N ∧ B (N + m + 1) = c * B N := by
    induction m with
    | zero =>
      refine ⟨⟨1, by simp, by simp⟩, b N, ?_, ?_⟩
      · rw [add_zero, hAr.eq hN, haN, zero_mul, add_zero]
      · rw [add_zero, hBr.eq hN, haN, zero_mul, add_zero]
    | succ m ih =>
      obtain ⟨⟨c₀, hA₀, hB₀⟩, c₁, hA₁, hB₁⟩ := ih
      refine ⟨⟨c₁, hA₁, hB₁⟩, b (N + m + 1) * c₁ + a (N + m + 1) * c₀, ?_, ?_⟩
      · rw [← add_assoc, hAr.eq (by omega), Nat.add_sub_cancel, hA₁, hA₀]
        ring
      · rw [← add_assoc, hBr.eq (by omega), Nat.add_sub_cancel, hB₁, hB₀]
        ring
  have hN1 : N - 1 + 1 = N := by omega
  rw [contFrac_dens_eq] at hBn
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = N + m := ⟨n + 1 - N, by omega⟩
  obtain ⟨c, hAc, hBc⟩ := (key m).1
  dsimp only [A, B] at hAc hBc
  rw [contFrac_convs_eq, contFrac_convs_eq, hN1, hm, hAc, hBc]
  rw [hm] at hBn
  have hc : c ≠ 0 := by
    rintro rfl
    exact hBn (by rw [zero_mul] at hBc; exact hBc)
  exact mul_div_mul_left _ _ hc

/-- *Casoratian identity* for two solutions {lean}`f` and {lean}`u` of
$`y(n + 1) = b_n y(n) + a_n y(n - 1)` ($`n \ge 1`):
$`f(m) u(m + 1) - f(m + 1) u(m) = (-1)^m \left(\prod_{j = 1}^m a_j\right) (f(0) u(1) - f(1) u(0))`.
-/
theorem casoratian_of_recurrence {a b f u : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (hu : IsRecurrenceSolution a b u) (m : ℕ) :
    f m * u (m + 1) - f (m + 1) * u m =
      (-1) ^ m * (∏ j ∈ Icc 1 m, a j) * (f 0 * u 1 - f 1 * u 0) := by
  rw [eq_contsAux_of_recurrence hf m, eq_contsAux_of_recurrence hf (m + 1),
    eq_contsAux_of_recurrence hu m, eq_contsAux_of_recurrence hu (m + 1)]
  linear_combination (f 0 * u 1 - f 1 * u 0) * contFrac_contsAux_det a b m

/-- Casoratian of a recurrence solution {lean}`f` against the denominator continuants $`B_{m-1}` of
{lean}`contFrac a b`: $`f(m) B_m - f(m + 1) B_{m-1} = (-1)^m \left(\prod_{j = 1}^m a_j\right) f(0)`.
-/
theorem casoratian_contFrac_contsAux_b {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (m : ℕ) :
    f m * ((contFrac a b).contsAux (m + 1)).b - f (m + 1) * ((contFrac a b).contsAux m).b =
      (-1) ^ m * (∏ j ∈ Icc 1 m, a j) * f 0 := by
  simpa using casoratian_of_recurrence hf (contFrac_contsAux_b_recurrence a b) m

/-- *Reduction-of-order telescoping.* If {lean}`f` and {lean}`u` solve the recurrence and {lean}`f`
vanishes nowhere on $`[N, n]`, then $`u(n) / f(n) - u(N) / f(N)` equals
$`(f(0) u(1) - f(1) u(0)) \sum_{m = N}^{n - 1} (-1)^m \left(\prod_{j = 1}^m a_j\right) / (f(m) f(m + 1))`.
-/
theorem IsRecurrenceSolution.div_sub_div_eq_mul_sum {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u) {N n : ℕ} (hn : N ≤ n)
    (hfN : ∀ k, N ≤ k → k ≤ n → f k ≠ 0) :
    u n / f n - u N / f N = (f 0 * u 1 - f 1 * u 0) *
      ∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1)) := by
  rw [← sum_Ico_sub (fun m => u m / f m) hn, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hmN, hmn⟩ := mem_Ico.1 hm
  have hfm : f m ≠ 0 := hfN m hmN hmn.le
  have hfm1 : f (m + 1) ≠ 0 := hfN (m + 1) (by omega) hmn
  have hcas := casoratian_of_recurrence hf hu m
  field_simp
  linear_combination hcas

end Field

/-! ### Convergence over a topological field -/

section TopologicalField

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- If {lean}`f` solves $`f(n + 1) = b_n f(n) + a_n f(n - 1)` ($`n \ge 1`) with $`f(0) \ne 0`, the
denominators {lean}`fun n => (contFrac a b).dens n` are eventually nonzero, and
{lean}`Tendsto (fun n => f (n + 1) / (contFrac a b).dens n) atTop (𝓝 0)`, then
{lean}`(contFrac a b).convs` tends to $`-f(1) / f(0)`.
-/
theorem tendsto_convs_contFrac_of_tendsto_div_dens {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hf0 : f 0 ≠ 0)
    (hdens : ∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0)
    (hlim : Tendsto (fun n => f (n + 1) / (contFrac a b).dens n) atTop (𝓝 0)) :
    Tendsto (contFrac a b).convs atTop (𝓝 (-f 1 / f 0)) := by
  have hlim' : Tendsto (fun n => (f (n + 1) / (contFrac a b).dens n) / f 0 - f 1 / f 0)
      atTop (𝓝 (-f 1 / f 0)) := by
    simpa [neg_div] using (hlim.div_const (f 0)).sub_const (f 1 / f 0)
  refine hlim'.congr' ?_
  filter_upwards [hdens] with n hdn
  -- `f(n + 1) = Aₙ f(0) + Bₙ f(1)`
  have hcomb := eq_contsAux_of_recurrence hf (n + 1)
  rw [contFrac_dens_eq] at hdn
  rw [contFrac_convs_eq, contFrac_dens_eq]
  field_simp [hdn, hf0]
  linear_combination hcomb

end TopologicalField

/-! ### Reduction-of-order convergence over a normed field -/

section NormedField

variable {K : Type*} [NormedField K]

/-- If $`\|u(n) / f(n)\| \to \infty` along a filter, then eventually $`u(n) \ne 0` and
$`f(n) / u(n) \to 0`. -/
theorem eventually_ne_zero_and_tendsto_div_of_tendsto_norm_div_atTop {α : Type*}
    {l : Filter α} {f u : α → K} (h : Tendsto (fun n => ‖u n / f n‖) l atTop) :
    (∀ᶠ n in l, u n ≠ 0) ∧ Tendsto (fun n => f n / u n) l (𝓝 0) := by
  rw [tendsto_norm_atTop_iff_cobounded] at h
  refine ⟨(h.eventually_ne_cobounded 0).mono fun n hn h0 => hn (by rw [h0, zero_div]), ?_⟩
  exact (tendsto_inv₀_cobounded.comp h).congr fun n => by simp [inv_div]

/-- If {lean}`f` is eventually nonzero and the reduction-of-order partial sums
$`\sum_{m = N}^{n - 1} (-1)^m \left(\prod_{j = 1}^m a_j\right) / (f(m) f(m + 1))` diverge in norm,
then $`\|u(n) / f(n)\| \to \infty` for every solution {lean}`u` whose Casoratian
{lean}`f 0 * u 1 - f 1 * u 0` against {lean}`f` is nonzero. -/
theorem IsRecurrenceSolution.tendsto_norm_div_atTop {a b f u : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u)
    (hW : f 0 * u 1 - f 1 * u 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    Tendsto (fun n => ‖u n / f n‖) atTop atTop := by
  obtain ⟨M, hfM⟩ := eventually_atTop.1 hne
  have hdivM := (tendsto_norm_sum_Ico_atTop_iff N M).1 hdiv
  rw [tendsto_norm_atTop_iff_cobounded] at hdivM ⊢
  -- `u(n) / f(n) = u(M) / f(M) + W S(n)` for `n ≥ M`
  refine ((tendsto_const_add_cobounded (u M / f M)).comp
    ((tendsto_mul_left_cobounded hW).comp hdivM)).congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [Function.comp_apply, Function.comp_apply,
    ← hf.div_sub_div_eq_mul_sum hu hn fun k hk _ => hfM k hk]
  ring

/-- Over a normed field, if {lean}`f` solves $`f(n + 1) = b_n f(n) + a_n f(n - 1)` ($`n \ge 1`) with
$`f(0) \ne 0`, {lean}`f` is eventually nonzero, and the reduction-of-order partial sums diverge in
norm, then {lean}`Tendsto (fun n => ‖(contFrac a b).dens n / f (n + 1)‖) atTop atTop`. -/
theorem tendsto_norm_contFrac_dens_div_atTop {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f)
    (hf0 : f 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    Tendsto (fun n => ‖(contFrac a b).dens n / f (n + 1)‖) atTop atTop := by
  -- the denominator continuants have Casoratian `f(0)` against `f`
  have h := hf.tendsto_norm_div_atTop (contFrac_contsAux_b_recurrence a b)
    (by simpa using hf0) hne hdiv
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun n => by
    rw [Function.comp_apply, contFrac_dens_eq]

/-- *Reduction-of-order convergence of {lean}`contFrac a b`*: if {lean}`f` solves
$`f(n + 1) = b_n f(n) + a_n f(n - 1)` ($`n \ge 1`) with $`f(0) \ne 0`, {lean}`f` is eventually
nonzero, and the partial sums $`\sum_{m = N}^{n - 1} (-1)^m (a_1 \cdots a_m) / (f(m) f(m + 1))`
diverge in norm, then the denominators {lean}`fun n => (contFrac a b).dens n` are eventually nonzero
and {lean}`(contFrac a b).convs` tends to $`-f(1) / f(0)`. -/
theorem tendsto_convs_contFrac_of_tendsto_norm_sum {a b f : ℕ → K}
    (hf : IsRecurrenceSolution a b f) (hf0 : f 0 ≠ 0) (hne : ∀ᶠ n in atTop, f n ≠ 0) {N : ℕ}
    (hdiv : Tendsto (fun n =>
      ‖∑ m ∈ Ico N n, (-1) ^ m * (∏ j ∈ Icc 1 m, a j) / (f m * f (m + 1))‖) atTop atTop) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (-f 1 / f 0)) := by
  obtain ⟨hdens_ne, hlim⟩ := eventually_ne_zero_and_tendsto_div_of_tendsto_norm_div_atTop
    (tendsto_norm_contFrac_dens_div_atTop hf hf0 hne hdiv)
  exact ⟨hdens_ne, tendsto_convs_contFrac_of_tendsto_div_dens hf hf0 hdens_ne hlim⟩

end NormedField

end TauCeti
