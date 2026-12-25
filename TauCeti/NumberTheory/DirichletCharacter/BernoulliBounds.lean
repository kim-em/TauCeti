/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.TrivialZeros.Basic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.ZetaValues
import scripts.DocRoles

set_option doc.verso true

/-!
# Size bounds for generalized Bernoulli numbers and the Bernoulli group determinant

From the uniform bound $`|B_k(x)| \le 4 k! / (2\pi)^k` on $`[0, 1]`
({name}`TauCeti.abs_bernoulliFun_le_four_mul_factorial_div`) and $`P_{k+1} \le 4^{k+1}` for the
primorial $`P_{k+1} = \operatorname{primorial}(k + 1)`, this file bounds the generalized Bernoulli
numbers $`B_k,\chi` of complex Dirichlet characters modulo $`N` and the nonzero integer
{name}`TauCeti.bernoulliGroupDet` $`M` $`k`, the Bernoulli group determinant of
{forward_lean}`(ZMod M)ˣ`.

## Main results

* {forward}`DirichletCharacter.norm_generalizedBernoulli_le`:
  $`\|B_k,\chi\| \le N^k \cdot 4 k! / (2\pi)^k`.
* {forward}`DirichletCharacter.norm_primorial_mul_natCast_mul_generalizedBernoulli_le`:
  $`\|P_{k+1} N B_k,\chi\| \le 16 N^{k+1} k!`. For $`k = e + 1` this reads
  $`|N P_{e+2} B_{e+1,\psi}| \le 16 N^{e+2} (e + 1)!`.
* {forward}`TauCeti.abs_primorialBernoulli_le`: the integers
  $`P_{k+1} M^k B_k(\langle t\rangle / M)` have absolute value at most $`16 M^k k!`.
* {forward}`TauCeti.abs_bernoulliGroupDet_le`: for $`k \ge 2`,
  $`|\operatorname{bernoulliGroupDet}(M, k)| \le (32 M^{k+1} k!)^{\varphi(M)}`.
* {forward}`TauCeti.sq_bernoulliGroupDet_le`: for $`k \ge 2` and $`M > 2`,
  $`\operatorname{bernoulliGroupDet}(M, k)^2 \le (64 M^{k+1} k!)^{\varphi(M)}`, so that
  $`\log |\operatorname{bernoulliGroupDet}(M, k)| \le \varphi(M) / 2 \cdot \log(64 M^{k+1} k!)`.

The determinant bounds go through the eigenvalue factorization
{name}`TauCeti.bernoulliGroupDet_eq_prod` over $`\mathbb{C}`: the $`\varphi(M)` eigenvalues are
$`2 P_{k+1} M B_k,\chi` for the characters with $`\chi(-1) = (-1)^k` and $`\pm2` for the others, and
above level two exactly half of the characters have each parity
({name}`DirichletCharacter.two_mul_card_apply_neg_one_eq`). Together with Washington's Lemma 5.26
this bounds the size of the Bernoulli group determinant of the full group {forward_lean}`(ZMod M)ˣ`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Chapter 4 (generalized
  Bernoulli numbers) and Lemma 5.26 (the group determinant).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/Cyclotomic/Voronoi.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cyclotomic/Voronoi.lean),
the size bound in the proof of the source's Stickelberger bound theorem (with the source's auxiliary
lemma bounding the product by a power of two). There the determinant is bounded entrywise by
Hadamard's inequality, giving $`|\det| \le \varphi(N)! (64 (e + 2)! N^{e+1} (e + 1)!)^{\varphi}(N)`;
here it is bounded through its eigenvalues, the Bernoulli values are normalised by the primorial
instead of factorials, and the Bernoulli polynomial bound is Tau Ceti's
{name}`TauCeti.abs_bernoulliFun_le_four_mul_factorial_div`.
-/

public section

open Finset Real
open scoped Nat

/-- $`P_{k+1} \cdot 4 k! / (2\pi)^k \le 16 k!`, from $`P_{k+1} \le 4^{k+1}` and $`4 \le 2\pi`. -/
private theorem primorial_mul_four_mul_factorial_div_le (k : ℕ) :
    (primorial (k + 1) : ℝ) * (4 * k ! / (2 * π) ^ k) ≤ 16 * k ! := by
  have hP : (primorial (k + 1) : ℝ) ≤ 4 ^ (k + 1) := mod_cast primorial_le_four_pow (k + 1)
  have h4 : (4 : ℝ) ^ k ≤ (2 * π) ^ k := by
    gcongr
    linarith [pi_gt_three]
  have hpos : (0 : ℝ) < (2 * π) ^ k := by positivity
  calc (primorial (k + 1) : ℝ) * (4 * k ! / (2 * π) ^ k)
      ≤ 4 ^ (k + 1) * (4 * k ! / (2 * π) ^ k) := by gcongr
    _ = 16 * k ! * (4 ^ k / (2 * π) ^ k) := by ring
    _ ≤ 16 * k ! * 1 := by gcongr; exact (div_le_one hpos).2 h4
    _ = 16 * k ! := mul_one _

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- *The size of a generalized Bernoulli number.* For a complex Dirichlet character {lean}`χ` modulo
{lean}`N`, $`\|B_k,\chi\| \le N^k \cdot 4 k! / (2\pi)^k`, where $`B_k,\chi` is the generalized
Bernoulli number at the modulus {lean}`N`. -/
theorem norm_generalizedBernoulli_le (χ : DirichletCharacter ℂ N) (k : ℕ) :
    ‖χ.generalizedBernoulli k‖ ≤ N ^ k * (4 * k ! / (2 * π) ^ k) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- each term `χ(a) Bₖ(ã / N)`, with `ã ∈ [1, N]`, has norm at most `4 k! / (2π)ᵏ`
  have hterm (a : ZMod N) : ‖χ a * algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval
      (((if a = 0 then N else a.val : ℕ) : ℚ) / N))‖ ≤ 4 * k ! / (2 * π) ^ k := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans ?_
    rw [eq_ratCast, Complex.norm_ratCast]
    refine TauCeti.abs_eval_bernoulli_natCast_div_le_four_mul_factorial_div k fun _ ↦ ?_
    split_ifs
    exacts [le_rfl, (ZMod.val_lt a).le]
  rw [generalizedBernoulli_def, norm_mul, eq_ratCast, Complex.norm_ratCast]
  calc |(((N : ℚ) ^ ((k : ℤ) - 1) : ℚ) : ℝ)| * ‖∑ a : ZMod N, _‖
      ≤ (N : ℝ) ^ ((k : ℤ) - 1) * ∑ _a : ZMod N, 4 * k ! / (2 * π) ^ k := by
        rw [Rat.cast_zpow, Rat.cast_natCast, abs_of_pos (zpow_pos hN _)]
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ hterm a)
    _ = N ^ k * (4 * k ! / (2 * π) ^ k) := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, zpow_sub₀ hN.ne',
          zpow_one, zpow_natCast, div_mul_cancel₀ _ hN.ne']

/-- *The size of $`P_{k+1} N B_k,\chi`.* For a complex Dirichlet character {lean}`χ` modulo
{lean}`N`, $`\|P_{k+1} N B_k,\chi\| \le 16 N^{k+1} k!`, where
$`P_{k+1} = \operatorname{primorial}(k + 1)`. For $`k = e + 1` this reads
$`|N P_{e+2} B_{e+1,\psi}| \le 16 N^{e+2} (e + 1)!`. -/
theorem norm_primorial_mul_natCast_mul_generalizedBernoulli_le (χ : DirichletCharacter ℂ N)
    (k : ℕ) :
    ‖(primorial (k + 1) : ℂ) * N * χ.generalizedBernoulli k‖ ≤ 16 * N ^ (k + 1) * k ! := by
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  calc (primorial (k + 1) : ℝ) * N * ‖χ.generalizedBernoulli k‖
      ≤ primorial (k + 1) * N * (N ^ k * (4 * k ! / (2 * π) ^ k)) := by
        gcongr
        exact χ.norm_generalizedBernoulli_le k
    _ = N ^ (k + 1) * (primorial (k + 1) * (4 * k ! / (2 * π) ^ k)) := by ring
    _ ≤ N ^ (k + 1) * (16 * k !) :=
        mul_le_mul_of_nonneg_left (primorial_mul_four_mul_factorial_div_le k) (by positivity)
    _ = 16 * N ^ (k + 1) * k ! := by ring

end DirichletCharacter

namespace TauCeti

open _root_.DirichletCharacter

/-- *The size of the Bernoulli entries.* $`|P_{k+1} M^k B_k(\langle t\rangle / M)| \le 16 M^k k!`.
-/
theorem abs_primorialBernoulli_le (M k : ℕ) (t : ZMod M) :
    |primorialBernoulli M k t| ≤ 16 * M ^ k * k ! := by
  have hcast : (primorialBernoulli M k t : ℝ) = primorial (k + 1) * M ^ k *
      (((Polynomial.bernoulli k).eval ((t.val : ℚ) / M) : ℚ) : ℝ) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (intCast_primorialBernoulli M k t)
  set b : ℝ := (((Polynomial.bernoulli k).eval ((t.val : ℚ) / M) : ℚ) : ℝ)
  have h : |b| ≤ 4 * k ! / (2 * π) ^ k :=
    abs_eval_bernoulli_natCast_div_le_four_mul_factorial_div k fun hM ↦
      have : NeZero M := ⟨hM⟩
      (ZMod.val_lt t).le
  have hR : (|primorialBernoulli M k t| : ℝ) ≤ 16 * M ^ k * k ! := by
    rw [hcast, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ k)]
    calc (primorial (k + 1) : ℝ) * M ^ k * |b|
        ≤ M ^ k * (primorial (k + 1) * (4 * k ! / (2 * π) ^ k)) := by
          rw [mul_comm (primorial (k + 1) : ℝ), mul_assoc]
          gcongr
      _ ≤ M ^ k * (16 * k !) :=
          mul_le_mul_of_nonneg_left (primorial_mul_four_mul_factorial_div_le k) (by positivity)
      _ = 16 * M ^ k * k ! := by ring
  exact_mod_cast hR

variable {M : ℕ} [NeZero M] {k : ℕ}

/-- The norm of an eigenvalue $`2 P_{k+1} M B_k,\chi - (-1)^k + \chi(-1)` of the Bernoulli group
matrix is at most $`32 M^{k+1} k!` when $`\chi(-1) = (-1)^k`, and is $`2` otherwise. -/
private theorem norm_bernoulliGroupEigenvalue_le (hk : 2 ≤ k) (χ : DirichletCharacter ℂ M) :
    ‖2 * ((primorial (k + 1) : ℂ) * M * χ.generalizedBernoulli k) - (-1) ^ k + χ (-1)‖ ≤
      if χ (-1) = (-1) ^ k then 32 * (M : ℝ) ^ (k + 1) * (k ! : ℝ) else 2 := by
  split_ifs with hχ
  · rw [hχ, sub_add_cancel, norm_mul, Complex.norm_ofNat]
    linarith [χ.norm_primorial_mul_natCast_mul_generalizedBernoulli_le k]
  · rcases χ.apply_neg_one_eq_neg_one_pow_or k with h | h
    · exact absurd h hχ
    · rw [(generalizedBernoulli_eq_zero_iff hk).2 h, h]
      simp [← two_mul]

/-- *The size of the Bernoulli group determinant.* For $`k \ge 2`,
$`|\operatorname{bernoulliGroupDet}(M, k)| \le (32 M^{k+1} k!)^{\varphi(M)}`. -/
theorem abs_bernoulliGroupDet_le (hk : 2 ≤ k) :
    |bernoulliGroupDet M k| ≤ (32 * M ^ (k + 1) * k !) ^ M.totient := by
  have hM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h1 : (2 : ℝ) ≤ 32 * M ^ (k + 1) * k ! := by
    have : (1 : ℝ) ≤ M ^ (k + 1) * k ! :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (mod_cast Nat.one_le_iff_ne_zero.2
        (Nat.factorial_ne_zero k))
    linarith
  have hR : (|bernoulliGroupDet M k| : ℝ) ≤ (32 * M ^ (k + 1) * k !) ^ M.totient := by
    rw [← Complex.norm_intCast, bernoulliGroupDet_eq_prod hk ℂ, norm_prod,
      ← card_eq_totient_of_hasEnoughRootsOfUnity ℂ M, Nat.card_eq_fintype_card,
      ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun χ _ ↦
      (norm_bernoulliGroupEigenvalue_le hk χ).trans ?_
    split_ifs
    exacts [le_rfl, h1]
  exact_mod_cast hR

/-- *The size of the Bernoulli group determinant, above level two.* For $`k \ge 2` and $`M > 2`,
$`\operatorname{bernoulliGroupDet}(M, k)^2 \le (64 M^{k+1} k!)^{\varphi(M)}`: half of the
$`\varphi(M)` eigenvalues are $`\pm2`, and the other half have absolute value at most
$`32 M^{k+1} k!`. -/
theorem sq_bernoulliGroupDet_le (hk : 2 ≤ k) (hM : 2 < M) :
    bernoulliGroupDet M k ^ 2 ≤ (64 * M ^ (k + 1) * k !) ^ M.totient := by
  classical
  set B : ℝ := 32 * (M : ℝ) ^ (k + 1) * (k ! : ℝ)
  -- the characters of parity `(-1)ᵏ` are half of all characters
  set c := #{χ : DirichletCharacter ℂ M | χ (-1) = (-1) ^ k}
  have hc : 2 * c = M.totient := by
    rw [← two_mul_card_apply_neg_one_eq hM (neg_one_pow_eq_or ℂ k), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hc' : #{χ : DirichletCharacter ℂ M | ¬χ (-1) = (-1) ^ k} = c := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ,
      ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
    omega
  have hR : (|bernoulliGroupDet M k| : ℝ) ≤ B ^ c * 2 ^ c := by
    rw [← Complex.norm_intCast, bernoulliGroupDet_eq_prod hk ℂ, norm_prod]
    refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun χ _ ↦
      norm_bernoulliGroupEigenvalue_le hk χ).trans_eq ?_
    rw [prod_ite, prod_const, prod_const, hc']
  have hR2 : ((bernoulliGroupDet M k ^ 2 : ℤ) : ℝ) ≤ (64 * M ^ (k + 1) * k !) ^ M.totient := by
    rw [Int.cast_pow, ← sq_abs, ← hc]
    calc |(bernoulliGroupDet M k : ℝ)| ^ 2 ≤ (B ^ c * 2 ^ c) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hR 2
      _ = (64 * M ^ (k + 1) * k ! : ℝ) ^ (2 * c) := by
          rw [← mul_pow, ← pow_mul, mul_comm c 2]
          congr 1
          simp only [B]
          ring
  exact_mod_cast hR2

end TauCeti
