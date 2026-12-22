/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.Algebra.ContinuedFractions.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of continuants, partial denominators, and bounds for the errors of convergents

For the continued fraction {name}`GenContFract.of` $`v` of an element $`v` of a floor field, this
file proves some complements to Mathlib's
{module}`Mathlib.Algebra.ContinuedFractions.Computation.Approximations`. Here $`A_n / B_n` is the
$`n`-th convergent {name}`GenContFract.convs` of {name}`GenContFract.of` $`v` at $`n`, and
$`b_{n+1}` is the partial denominator given by the $`n`-th entry of {name}`GenContFract.partDens` of
{name}`GenContFract.of` $`v` being $`b_{n+1}`.

* {forward}`GenContFract.exists_int_contsAux_eq`: the continuants
  $`\operatorname{contsAux}(n) = \langle A_{n-1}, B_{n-1}\rangle` are pairs of integers, since the
  partial numerators are $`1` and the partial denominators are integers.
* {forward}`GenContFract.of_nums_mul_dens_succ_sub`: if the continued fraction has not terminated at
  $`n`, then $`A_n B_{n+1} - B_n A_{n+1} = (-1)^{n + 1}`. This is Mathlib's
  {name}`SimpContFract.determinant` for {name}`SimpContFract.of` $`v`, stated for
  {name}`GenContFract.of` $`v`.
* {forward}`GenContFract.of_den_le_partDen_add_one_mul_den`: $`B_{n+1} \le (b_{n+1} + 1) B_n`.
  Together with Mathlib's lower bound {name}`GenContFract.le_of_succ_get?_den`,
  $`b_{n+1} B_n \le B_{n+1}`, this places the ratio $`B_{n+1} / B_n` between $`b_{n+1}` and
  $`b_{n+1} + 1`.
* {forward}`GenContFract.exists_sub_convs_eq_neg_one_pow_div`: if the continued fraction has not
  terminated at $`n`, then $`v - A_n / B_n = (-1)^n / D` for some $`D` with
  $`0 < D < B_n (B_n + B_{n+1})`. This is Mathlib's {name}`GenContFract.sub_convs_eq` with
  $`D = B_n (\xi_{n+1} B_n + B_{n-1})`, where the complete quotient $`\xi_{n+1}` is less than
  $`b_{n+1} + 1` and $`B_{n+1} = b_{n+1} B_n + B_{n-1}`. It gives both the sign and the size of the
  error.
* {forward}`GenContFract.one_div_lt_abs_sub_convs`: if the continued fraction has not terminated at
  $`n`, then $`1 / (B_n (B_n + B_{n+1})) < |v - A_n / B_n|`. Together with Mathlib's upper bound
  {name}`GenContFract.abs_sub_convs_le`, $`|v - A_n / B_n| \le 1 / (B_n B_{n+1})`, this determines
  the error of a convergent up to a factor of two.
* {forward}`GenContFract.exists_nat_partDens_get?_eq`: the partial denominators are natural numbers.
* {forward}`GenContFract.two_le_of_partDen_of_terminatedAt_succ`: the last partial denominator of a
  terminating expansion is at least $`2`.

## References

* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), ch. 1, Exercise 1.7.
* J. Sondow, _Irrationality measures, irrationality bases, and a theorem of Jarnik_, §3.
-/

public section

open GenContFract (of)

namespace GenContFract

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- The continuants $`\langle A_{n-1}, B_{n-1}\rangle` of the continued fraction of {lean}`v` are
pairs of integers. -/
theorem exists_int_contsAux_eq (v : K) (n : ℕ) :
    ∃ a b : ℤ, (of v).contsAux n = ⟨a, b⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp [zeroth_contAux_eq_one_zero]⟩
  | one => exact ⟨⌊v⌋, 1, by simp [first_contAux_eq_h_one, of_h_eq_floor]⟩
  | more n ih₀ ih₁ =>
    obtain ⟨a₀, b₀, h₀⟩ := ih₀
    obtain ⟨a₁, b₁, h₁⟩ := ih₁
    cases hs : (of v).s.get? n with
    | none =>
      exact ⟨a₁, b₁, (contsAux_stable_step_of_terminated (terminatedAt_iff_s_none.2 hs)).trans h₁⟩
    | some gp =>
      obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
      refine ⟨z * a₁ + a₀, z * b₁ + b₀, ?_⟩
      rw [contsAux_recurrence hs h₀ h₁, ha, hz]
      push_cast
      ring_nf

variable {v : K} {n : ℕ}

/-- The determinant identity $`A_n B_{n+1} - B_n A_{n+1} = (-1)^{n + 1}` for the continuants of the
continued fraction of {lean}`v`, before it terminates. This is {name}`SimpContFract.determinant` for
{lean}`SimpContFract.of v`, whose underlying continued fraction is {lean}`of v`. -/
theorem of_nums_mul_dens_succ_sub (hn : ¬(of v).TerminatedAt n) :
    (of v).nums n * (of v).dens (n + 1) - (of v).dens n * (of v).nums (n + 1) =
      (-1) ^ (n + 1) :=
  (SimpContFract.of v).determinant hn

variable [IsStrictOrderedRing K]

/-- The next convergent denominator is at most the current one times one plus the next
partial denominator. Together with {name}`le_of_succ_get?_den`, this bounds their ratio. -/
theorem of_den_le_partDen_add_one_mul_den {b : K}
    (hb : (of v).partDens.get? n = some b) :
    (of v).dens (n + 1) ≤ (b + 1) * (of v).dens n := by
  obtain ⟨gp, hs, rfl⟩ := exists_s_b_of_partDen hb
  -- `Bₙ₋₁ ≤ Bₙ`, where `B₋₁ = 0`.
  have hprev : ((of v).contsAux n).b ≤ ((of v).contsAux (n + 1)).b := by
    cases n with
    | zero => simp [zeroth_contAux_eq_one_zero, first_contAux_eq_h_one]
    | succ n =>
      simpa only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux] using
        (of_den_mono (v := v) (n := n))
  simpa only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
    contsAux_recurrence hs rfl rfl, of_partNum_eq_one (partNum_eq_s_a hs),
    one_mul, add_mul] using add_le_add_right hprev (gp.b * ((of v).contsAux (n + 1)).b)

/-- The exact error of a convergent before termination: $`v - A_n / B_n = (-1)^n / D` for a positive
$`D` less than $`B_n (B_n + B_{n+1})`. Here $`D = B_n (\xi_{n+1} B_n + B_{n-1})`, where the complete
quotient $`\xi_{n+1}` is less than $`b_{n+1} + 1` and $`B_{n+1} = b_{n+1} B_n + B_{n-1}`. -/
theorem exists_sub_convs_eq_neg_one_pow_div (hn : ¬(of v).TerminatedAt n) :
    ∃ D : K, 0 < D ∧ D < (of v).dens n * ((of v).dens n + (of v).dens (n + 1)) ∧
      v - (of v).convs n = (-1) ^ n / D := by
  obtain ⟨gp, hs⟩ : ∃ gp, (of v).s.get? n = some gp := Option.ne_none_iff_exists'.1 hn
  obtain ⟨ifp', hstream', hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp, hstream, hfr, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream'
  have hdens : (of v).dens n = ((of v).contsAux (n + 1)).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  -- The recurrence `Bₙ₊₁ = bₙ₊₁ Bₙ + Bₙ₋₁`, with `bₙ₊₁ = ⌊ξₙ₊₁⌋` and `ξₙ₊₁ = fr⁻¹`.
  have hdens' : (of v).dens (n + 1) =
      ⌊ifp.fr⁻¹⌋ * ((of v).contsAux (n + 1)).b + ((of v).contsAux n).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, contsAux_recurrence hs rfl rfl,
      of_partNum_eq_one (partNum_eq_s_a hs), ← hb]
    simp [IntFractPair.of]
  set B := ((of v).contsAux (n + 1)).b
  set pB := ((of v).contsAux n).b
  -- `fib_le_of_contsAux_b` at `n + 1` asks for non-termination at `n + 1 - 2`, that is, at `n - 1`.
  have hterm : ¬(of v).TerminatedAt (n + 1 - 2) := mt (terminated_stable (by omega)) hn
  have hB : 0 < B :=
    (fib_le_of_contsAux_b (v := v) (n := n + 1) (Or.inr hterm)).trans_lt'
      (mod_cast Nat.fib_pos.2 n.succ_pos)
  have hpB : 0 ≤ pB := zero_le_of_contsAux_b
  have hfr' : 0 < ifp.fr⁻¹ :=
    inv_pos.2 ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)
  refine ⟨B * (ifp.fr⁻¹ * B + pB), by positivity, ?_, ?_⟩
  · rw [hdens, hdens']
    refine mul_lt_mul_of_pos_left ?_ hB
    linarith [mul_lt_mul_of_pos_right (Int.lt_floor_add_one ifp.fr⁻¹) hB]
  · rw [sub_convs_eq hstream, ite_eq_right hfr]

/-- The error of a convergent exceeds $`1 / (B_n (B_n + B_{n+1}))`. Together with
{name}`GenContFract.abs_sub_convs_le` this determines $`|v - A_n / B_n|` up to a factor of two. -/
theorem one_div_lt_abs_sub_convs (hn : ¬(of v).TerminatedAt n) :
    1 / ((of v).dens n * ((of v).dens n + (of v).dens (n + 1))) < |v - (of v).convs n| := by
  obtain ⟨D, hD, hlt, herr⟩ := exists_sub_convs_eq_neg_one_pow_div hn
  rw [herr, abs_div, abs_neg_one_pow, abs_of_pos hD]
  exact one_div_lt_one_div_of_lt hD hlt

/-- Before termination, the partial denominator $`b_{n+1}` exists and is a natural number. -/
theorem exists_nat_partDens_get?_eq (hn : ¬(of v).TerminatedAt n) :
    ∃ a : ℕ, (of v).partDens.get? n = some (a : K) := by
  obtain ⟨gp, hs⟩ : ∃ gp, (of v).s.get? n = some gp := Option.ne_none_iff_exists'.1 hn
  have hb := partDen_eq_s_b hs
  obtain ⟨z, hz⟩ := exists_int_eq_of_partDen hb
  have hz0 : 0 ≤ z := by exact_mod_cast hz ▸ zero_le_one.trans (of_one_le_get?_partDen hb)
  lift z to ℕ using hz0
  exact ⟨z, by rw [hb, hz, Int.cast_natCast]⟩

/-- The last partial denominator of a terminating continued fraction is at least $`2`: if $`b_{n+1}`
exists but the expansion terminates at $`n + 1`, then the complete quotient $`\xi_{n+1} > 1` is an
integer, namely $`b_{n+1}`. -/
theorem two_le_of_partDen_of_terminatedAt_succ {b : K} (hb : (of v).partDens.get? n = some b)
    (ht : (of v).TerminatedAt (n + 1)) : 2 ≤ b := by
  obtain ⟨gp, hs, rfl⟩ := exists_s_b_of_partDen hb
  obtain ⟨ifp, hstream, hbfloor⟩ :=
    IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp', hstream', hfr', rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream
  -- Mathlib has no projection lemmas for `IntFractPair.of`; by definition it is the pair
  -- `(⌊x⌋, Int.fract x)`.
  have hofb : (IntFractPair.of ifp'.fr⁻¹).b = ⌊ifp'.fr⁻¹⌋ := rfl
  have hoffr : (IntFractPair.of ifp'.fr⁻¹).fr = Int.fract ifp'.fr⁻¹ := rfl
  -- Termination at `n + 1` says that the fractional part of `ξₙ₊₁ = ifp'.fr⁻¹` vanishes.
  have hfract : Int.fract ifp'.fr⁻¹ = 0 := by
    obtain h | ⟨ifp'', h, h0⟩ := IntFractPair.succ_nth_stream_eq_none_iff.1
      (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.1 ht)
    · simp [hstream] at h
    · rw [hstream, Option.some_inj] at h
      rwa [← h, hoffr] at h0
  have hlt : 1 < ifp'.fr⁻¹ := (one_lt_inv₀ ((IntFractPair.nth_stream_fr_nonneg hstream').lt_of_ne'
    hfr')).2 (IntFractPair.nth_stream_fr_lt_one hstream')
  -- So `ξₙ₊₁ = ⌊ξₙ₊₁⌋ = bₙ₊₁` is an integer greater than `1`.
  rw [Int.fract, sub_eq_zero] at hfract
  rw [hfract] at hlt
  rw [← hbfloor, hofb]
  have h1 : (1 : ℤ) < ⌊ifp'.fr⁻¹⌋ := by exact_mod_cast hlt
  exact_mod_cast h1

end GenContFract
