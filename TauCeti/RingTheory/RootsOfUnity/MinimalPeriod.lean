/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal periods of prime powers of primitive roots of unity

For a commutative monoid $`M`, $`q > 1`, and a primitive $`(q^n - 1)`-th root of unity $`\xi : M`,
if $`r \mid q - 1` for every prime $`r \mid n` (and $`4 \mid q - 1` when $`2 \mid n`), then every
prime power $`\xi^{l^a}` ($`l` prime) has full minimal period $`n` under $`x \mapsto x^q`, so the
first $`n` iterates $`(\xi^{l^a})^{q^i}` ($`0 \le i < n`) are pairwise distinct.

## Main results

* {forward}`IsPrimitiveRoot.minimalPeriod_pow_prime_pow`:
  $`\operatorname{minimalPeriod}(x \mapsto x^q, \xi^{l^a}) = n`.
* {forward}`IsPrimitiveRoot.injOn_Iio_pow_pow_prime_pow`: $`(\xi^{l^a})^{q^i}` are distinct for
  $`i < n`.

## Attribution

Adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC),
[src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/LabelCharacters.lean)
(the source's lemma on injectivity on $`[0, n)` of powers $`\xi^{q^i}` of a primitive root),
generalized to an arbitrary commutative monoid $`M`, $`q > 1`, and degree $`n` whose prime factors
$`r` divide $`q - 1` (with $`4 \mid q - 1` if $`2 \mid n`).
-/

public section

namespace IsPrimitiveRoot

/-- If $`1 < q`, $`r \mid q - 1` for every prime $`r \mid n`, and $`4 \mid q - 1` when $`2 \mid n`,
then any prime power $`\xi^{l^a}` ({lean}`l` prime) of a primitive $`(q^n - 1)`-th root of unity
{lean}`ξ` has minimal period {lean}`n` under $`x \mapsto x^q`. -/
theorem minimalPeriod_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n := by
  have hqn_pos : 0 < q ^ n - 1 := Nat.pow_sub_one_pos_of_forall_prime_dvd hq hdvd
  have hn : n ≠ 0 := by rintro rfl; simp at hqn_pos
  have hu : IsUnit (ξ ^ l ^ a) := (hξ.isUnit hqn_pos.ne').pow (l ^ a)
  have hper_iff (k : ℕ) := hu.isPeriodicPt_pow_iff (zero_lt_one.trans hq) k
  have hd_dvd : Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) ∣ n :=
    ((hper_iff n).mpr (by rw [pow_right_comm, hξ.pow_eq_one, one_pow])).minimalPeriod_dvd
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) (le_of_not_gt fun hd_lt ↦ ?_)
  -- Suppose `d < n`, and let `r = minFac (n / d)` so `d ∣ k := n / r`. Then `ξ ^ l ^ a` is
  -- periodic of period `k`, meaning `(ξ ^ (q ^ k - 1)) ^ l ^ a = 1`. Since `ξ ^ (q ^ k - 1)` has
  -- order `(q ^ n - 1) / (q ^ k - 1) = ∑ i < r, (q ^ k) ^ i`, this geometric sum divides `l ^ a`,
  -- contradicting `Nat.geom_sum_not_dvd_prime_pow`.
  set d := Function.minimalPeriod (· ^ q) (ξ ^ l ^ a)
  set r := (n / d).minFac
  have hr : r.Prime :=
    Nat.minFac_prime ((Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by simpa using hd_lt)).ne'
  have hr_dvd_n : r ∣ n := (Nat.minFac_dvd (n / d)).trans (Nat.div_dvd_of_dvd hd_dvd)
  set k := n / r
  have hkr : k * r = n := Nat.div_mul_cancel hr_dvd_n
  have hper_k : (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    obtain ⟨c, hc⟩ := Nat.minFac_dvd (n / d)
    have hd_eq : k = d * c := Nat.eq_of_mul_eq_mul_right hr.pos
      (by rw [hkr, mul_right_comm, mul_assoc, ← hc, Nat.mul_div_cancel' hd_dvd])
    exact (hper_iff k).mp (hd_eq ▸ (Function.isPeriodicPt_minimalPeriod (· ^ q) _).mul_const c)
  have hqk_gt : 1 < q ^ k := one_lt_pow₀ hq (fun hk0 ↦ hn (by rw [← hkr, hk0, zero_mul]))
  have hmod_r : q ^ k ≡ 1 [MOD r] := by
    simpa only [one_pow] using ((Nat.modEq_iff_dvd' hq.le).mpr (hdvd r hr hr_dvd_n)).symm.pow k
  have hmod_4 : r = 2 → q ^ k ≡ 1 [MOD 4] := fun hr2 ↦ by
    simpa only [one_pow] using
      ((Nat.modEq_iff_dvd' hq.le).mpr (h4 (hr2 ▸ hr_dvd_n))).symm.pow k
  have hgeom : (q ^ k - 1) * ∑ i ∈ Finset.range r, (q ^ k) ^ i = q ^ n - 1 := by
    rw [mul_comm, geom_sum_mul_of_one_le hqk_gt.le, ← pow_mul, hkr]
  have : Fact r.Prime := ⟨hr⟩
  exact Nat.geom_sum_not_dvd_prime_pow a hqk_gt hmod_r hmod_4 hl
    ((hξ.pow hqn_pos hgeom.symm).dvd_of_pow_eq_one (l ^ a) (by rw [pow_right_comm, hper_k]))

/-- If $`1 < q`, $`r \mid q - 1` for every prime $`r \mid n`, and $`4 \mid q - 1` when $`2 \mid n`,
then $`(\xi^{l^a})^{q^i}` ($`0 \le i < n`) are pairwise distinct for any primitive $`(q^n - 1)`-th
root of unity {lean}`ξ` and prime {lean}`l`. -/
theorem injOn_Iio_pow_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    (Set.Iio n).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ q ^ i := by
  simpa only [hξ.minimalPeriod_pow_prime_pow a hq hdvd h4 hl, pow_iterate] using
    Function.iterate_injOn_Iio_minimalPeriod (f := fun y : M ↦ y ^ q) (x := ξ ^ l ^ a)

end IsPrimitiveRoot
