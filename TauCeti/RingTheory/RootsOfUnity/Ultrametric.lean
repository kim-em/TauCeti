/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Nat.Factorization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Distance from $`1` of primitive roots of unity in ultrametric fields

Let $`K` be a normed field with an ultrametric norm and $`\zeta \in K` a primitive $`k`-th root of
unity, $`k \ne 0`. Every power of $`\zeta` is at most as far from $`1` as $`\zeta`, and each
primitive $`k`-th root of unity is a power of every other, so all primitive $`k`-th roots of unity
are at the same distance from $`1`. The cyclotomic polynomial $`\Phi_k = \prod (X - \eta)`, the
product over these roots $`\eta`, then gives $`\|\zeta - 1\|^{\varphi}(k) = \|\Phi_k(1)\|`. For
$`k = p^{n + 1}` a prime power $`\Phi_k(1) = p`, so

$`\|\zeta - 1\|^{\varphi}(p^{n + 1}) = \|p\|`.

Over a normed field over $`\mathbb{Q}_p`, where $`\|p\| = p^{-1}`, this is the value
$`1 / (p^n (p - 1))` of the normalised valuation of $`\zeta - 1`, which computes the coordinates of
finite-order characters of $`\mathbb{Z}_p^x` from their conductors.

Following Mathlib's {name}`IsPrimitiveRoot.norm'_eq_one`, the primed names distinguish the norm
$`\|\cdot\|` from {name}`Algebra.norm`, which the unprimed names refer to. These are
{name (scope := "Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots")}`IsPrimitiveRoot.norm_sub_one_of_prime_ne_two`
and its primed variant
{name (scope := "Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots")}`IsPrimitiveRoot.norm_sub_one_of_prime_ne_two'`
together with
{name (scope := "Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots")}`IsPrimitiveRoot.norm_sub_one_two`

## Main results

* {forward}`IsPrimitiveRoot.norm'_sub_one_eq`: two primitive $`k`-th roots of unity are at the same
  distance from $`1`.
* {forward}`IsPrimitiveRoot.norm'_sub_one_pow_totient`:
  $`\|\zeta - 1\|^{\varphi}(k) = \|\Phi_k(1)\|`.
* {forward}`IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`:
  $`\|\zeta - 1\|^{\varphi}(p^{n + 1}) = \|p\|`.
* {forward}`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`:
  $`\|\zeta^j - 1\| = \|\zeta - 1\|^{p^{\operatorname{factorization}(j)(p)}}` for a primitive
  $`p^{h + 1}`-th root $`\zeta` ($`p` prime), $`j \ne 0`, and
  {forward_lean}`(j : ℕ).factorization (p : ℕ) ≤ (h : ℕ)`.
* {forward}`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`: $`c \le \|\zeta^j - 1\|` whenever
  $`p` is prime, $`\zeta^{p^h} = 1`, $`1 \le j \le m`, and $`\|(p : K)\| < c \le \|\zeta - 1\|^m`.

## Provenance

{forward}`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow` and
{forward}`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one` are adapted from the source's lemma
on the valuation of $`\zeta^j - 1` for a primitive root $`\zeta` and the source's lower-bound lemma
on the valuation of $`\zeta^j - 1` in
[grh/src/Lib/General/NumberTheory/GaussValuation.lean][GaussValuation] of
https://github.com/lsernau/grh-lean (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\operatorname{intQpBar}(\mathcal{l})` to arbitrary ultrametric normed
fields and stated with norms.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., GTM 83, Chapters 1–2.

[GaussValuation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/GaussValuation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial

namespace IsPrimitiveRoot

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {k : ℕ} {ζ η : K}

/-- In an ultrametric normed field, two primitive {lean}`k`-th roots of unity, $`k \ne 0`, are at
the same distance from $`1`. -/
theorem norm'_sub_one_eq (hζ : IsPrimitiveRoot ζ k) (hη : IsPrimitiveRoot η k) (hk : k ≠ 0) :
    ‖η - 1‖ = ‖ζ - 1‖ := by
  have : NeZero k := ⟨hk⟩
  -- each of the two roots is a power of the other
  have key {ζ η : K} (hζ : IsPrimitiveRoot ζ k) (hη : IsPrimitiveRoot η k) :
      ‖η - 1‖ ≤ ‖ζ - 1‖ := by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
    exact TauCeti.norm_pow_sub_one_le_norm_sub_one (hζ.isOfFinOrder hk).norm_eq_one.le i
  exact (key hζ hη).antisymm (key hη hζ)

/-- In an ultrametric normed field, a primitive {lean}`k`-th root of unity {lean}`ζ`, $`k \ne 0`,
satisfies $`\|\zeta - 1\|^{\varphi}(k) = \|\Phi_k(1)\|`, where $`\Phi_k` is the {lean}`k`-th
cyclotomic polynomial. -/
theorem norm'_sub_one_pow_totient (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) :
    ‖ζ - 1‖ ^ k.totient = ‖(cyclotomic k K).eval 1‖ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod, ← hζ.card_primitiveRoots,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη ↦ ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1 η,
    (isPrimitiveRoot_of_mem_primitiveRoots hη).norm'_sub_one_eq hζ hk]

/-- In an ultrametric normed field, a primitive $`p^{n + 1}`-th root of unity {lean}`ζ`, {lean}`p`
prime, satisfies $`\|\zeta - 1\|^{\varphi}(p^{n + 1}) = \|p\|`. -/
theorem norm'_sub_one_pow_totient_prime_pow {p n : ℕ} [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = ‖(p : K)‖ := by
  rw [hζ.norm'_sub_one_pow_totient (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    eval_one_cyclotomic_prime_pow]

/-- In an ultrametric normed field, if {lean}`ζ` is a primitive $`p^{h + 1}`-th root of unity
({lean}`p` prime) and $`j \ne 0` has {lean}`j.factorization p ≤ h`, then
{lean}`‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)`. -/
theorem norm'_pow_sub_one_eq_pow {p h j : ℕ} (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ (p ^ (h + 1))) (hj : j ≠ 0) (hjh : j.factorization p ≤ h) :
    ‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := j.factorization p
  set j' := j / p ^ t
  have hj_eq : p ^ t * j' = j := Nat.ordProj_mul_ordCompl_eq_self j p
  have hj' : ¬ p ∣ j' := Nat.not_dvd_ordCompl hp hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  have hord : IsPrimitiveRoot ((ζ ^ p ^ t) ^ j') (p ^ (k + 1)) :=
    (hζ.pow (pow_pos hp.pos _) (by ring)).pow_of_coprime j'
      ((hp.coprime_iff_not_dvd.2 hj').pow_left _).symm
  have hφ : (p ^ (t + k + 1)).totient = p ^ t * (p ^ (k + 1)).totient := by
    simp only [Nat.totient_prime_pow_succ hp, pow_add p t k, mul_assoc]
  have hpow : ‖ζ ^ j - 1‖ ^ (p ^ (t + k + 1)).totient =
      (‖ζ - 1‖ ^ (p ^ t)) ^ (p ^ (t + k + 1)).totient :=
    -- both sides equal `‖p‖ ^ p ^ t`
    calc ‖ζ ^ j - 1‖ ^ (p ^ (t + k + 1)).totient
        _ = (‖(ζ ^ p ^ t) ^ j' - 1‖ ^ (p ^ (k + 1)).totient) ^ p ^ t := by
          rw [← hj_eq, pow_mul, hφ, pow_mul']
        _ = ‖(p : K)‖ ^ p ^ t := by rw [hord.norm'_sub_one_pow_totient_prime_pow]
        _ = (‖ζ - 1‖ ^ (p ^ (t + k + 1)).totient) ^ p ^ t := by
          rw [hζ.norm'_sub_one_pow_totient_prime_pow]
        _ = (‖ζ - 1‖ ^ p ^ t) ^ (p ^ (t + k + 1)).totient := pow_right_comm _ _ _
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.totient_pos.2 (pow_pos hp.pos _)).ne').1 hpow

end IsPrimitiveRoot

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- In an ultrametric normed field, if $`\zeta^{p^h} = 1` ({lean}`p` prime) and
$`\|(p : K)\| < c \le \|\zeta - 1\|^m`, then $`c \le \|\zeta^j - 1\|` for every $`1 \le j \le m`. -/
theorem TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one {p h m j : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : ζ ^ p ^ h = 1) (hj : 1 ≤ j) (hjm : j ≤ m) {c : ℝ}
    (hc : ‖(p : K)‖ < c) (hζc : c ≤ ‖ζ - 1‖ ^ m) :
    c ≤ ‖ζ ^ j - 1‖ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = p ^ k :=
    (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hζ)
  rcases k with _ | k
  · have h1 : ζ = 1 := orderOf_eq_one_iff.1 (hk.trans (pow_zero p))
    have hm0 : m ≠ 0 := by omega
    rw [h1, sub_self, norm_zero, zero_pow hm0] at hζc
    exact absurd ((norm_nonneg (p : K)).trans_lt (hc.trans_le hζc)) (lt_irrefl 0)
  have hord : IsPrimitiveRoot ζ (p ^ (k + 1)) := hk ▸ IsPrimitiveRoot.orderOf ζ
  have hle1 : ‖ζ - 1‖ ≤ 1 := by
    have hζ1 : ‖ζ‖ = 1 := (hord.isOfFinOrder (pow_ne_zero _ hp.ne_zero)).norm_eq_one
    simpa only [sub_eq_add_neg, hζ1, norm_neg, norm_one, max_self] using
      IsUltrametricDist.norm_add_le_max ζ (-1)
  have hm_lt : m < (p ^ (k + 1)).totient := by
    by_contra hge
    have hle : ‖ζ - 1‖ ^ m ≤ ‖(p : K)‖ := by
      rw [← hord.norm'_sub_one_pow_totient_prime_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hle1 (Nat.le_of_not_lt hge)
    exact (hc.trans_le (hζc.trans hle)).false
  have hpow_le : p ^ j.factorization p ≤ m :=
    (Nat.le_of_dvd hj (Nat.ordProj_dvd j p)).trans hjm
  have hval_le : j.factorization p ≤ k :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1
      (hpow_le.trans_lt (hm_lt.trans_le (Nat.totient_le _))))
  rw [hord.norm'_pow_sub_one_eq_pow hp (by omega) hval_le]
  exact hζc.trans (pow_le_pow_of_le_one (norm_nonneg _) hle1 hpow_le)
