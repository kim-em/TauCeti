/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Adjoin.Basic
import TauCeti.Data.ZMod.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers of an element of finite order generating the same algebra

Let $`x` be an element of an $`R`-algebra with $`x^n = 1` for some $`n \ne 0`, and suppose that
$`x^{\mathcal{l}}` comes from $`R`. Then for every $`b` prime to $`\mathcal{l}` the power $`x^b`
generates the same $`R`-subalgebra as $`x`: replacing $`\mathcal{l}` by $`\gcd \mathcal{l} n`, if
$`b \cdot u \equiv 1` modulo $`\mathcal{l}`, then $`(x^b)^u` is $`x` times a power of
$`x^{\mathcal{l}}`, and the finite order of $`x` makes this exact without inverting anything.

For a primitive $`m\ell`-th root of unity $`\zeta` over $`K = F(\mu_m)` with $`\mathcal{l} \mid m`,
this says that each power $`\zeta^b` with $`b` prime to $`\mathcal{l}` generates $`F(\mu_{m\ell})`
over $`K`, which computes its minimal polynomial and its norm.
-/

public section

namespace Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The case $`\mathcal{l} \mid n` of {forward}`Algebra.adjoin_singleton_pow_eq_of_coprime`. -/
private theorem adjoin_singleton_pow_eq_of_coprime_of_dvd {x : A} {n ℓ b : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) (hℓ : ℓ ∣ n) (hxℓ : x ^ ℓ ∈ Set.range (algebraMap R A)) (hb : b.Coprime ℓ) :
    adjoin R {x ^ b} = adjoin R {x} := by
  obtain ⟨c, hc⟩ := hxℓ
  refine le_antisymm (adjoin_le ?_) (adjoin_le ?_)
  · simpa using pow_mem (self_mem_adjoin_singleton R x) b
  rw [Set.singleton_subset_iff, SetLike.mem_coe]
  set u := ((b : ZMod ℓ)⁻¹).val
  have hk : b * u ≡ 1 [MOD ℓ] := ZMod.mul_val_inv_modEq_one hb
  -- The exponent `e = 1 + (n - 1) * b * u` is divisible by `ℓ`, and `b * u + e = 1 + n * (b * u)`.
  set e := 1 + (n - 1) * (b * u)
  have hsum : b * u + e = 1 + n * (b * u) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    simp only [e, Nat.add_sub_cancel]
    ring
  obtain ⟨t, ht⟩ : ℓ ∣ e := by
    refine (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel hk ?_)
    rw [zero_add, add_comm, hsum]
    have : n * (b * u) ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_left hℓ _)
    simpa using this.add_left 1
  have hxe : x = (x ^ b) ^ u * algebraMap R A (c ^ t) := by
    rw [map_pow, hc, ← pow_mul, ← pow_mul, ← pow_add, ← ht, hsum, pow_add, pow_mul, hx, one_pow,
      mul_one, pow_one]
  have hmem := mul_mem (pow_mem (self_mem_adjoin_singleton R (x ^ b)) u)
    (algebraMap_mem (adjoin R {x ^ b}) (c ^ t))
  rwa [← hxe] at hmem

/-- If $`x^n = 1` with $`n \ne 0` and $`x^{\mathcal{l}}` lies in the image of {lean}`R`, then every
power $`x^b` with {lean}`b` prime to {lean}`ℓ` generates the same {lean}`R`-subalgebra as {lean}`x`.
The hypothesis $`n \ne 0` is needed: over $`\mathbb{Z}`, $`x = \sqrt{2}` has $`x^2 \in \mathbb{Z}`,
but $`\mathbb{Z}[2\sqrt{2}] = \mathbb{Z}[x^3]` is smaller than $`\mathbb{Z}[\sqrt{2}]`. -/
theorem adjoin_singleton_pow_eq_of_coprime {x : A} {n ℓ b : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1)
    (hxℓ : x ^ ℓ ∈ Set.range (algebraMap R A)) (hb : b.Coprime ℓ) :
    adjoin R {x ^ b} = adjoin R {x} := by
  -- Replace `ℓ` by `gcd ℓ n`, which divides `n`: `x ^ gcd ℓ n` is a power of `x ^ ℓ`.
  refine adjoin_singleton_pow_eq_of_coprime_of_dvd hn hx (Nat.gcd_dvd_right ℓ n) ?_
    (hb.coprime_dvd_right (Nat.gcd_dvd_left ℓ n))
  obtain ⟨c, hc⟩ := hxℓ
  rcases (Nat.gcd_le_right (m := ℓ) (n := n) (Nat.pos_of_ne_zero hn)).lt_or_eq with hlt | heq
  · obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_gcd hlt
    exact ⟨c ^ u, by rw [map_pow, hc, ← pow_mul, pow_eq_pow_mod _ hx, hu]⟩
  · exact ⟨1, by rw [heq, hx, map_one]⟩

end Algebra
