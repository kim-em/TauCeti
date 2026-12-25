/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of special linear groups over $`\mathbb{Z}/N\mathbb{Z}`

The order of $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})` is $`N^3 \prod_{p \mid N} (1 - 1/p^2)`.
It is the index of the principal congruence subgroup $`\Gamma(N)` in
$`\operatorname{SL}_2(\mathbb{Z})`, and for $`N \ge 3` twice the index in
$`\operatorname{PSL}_2(\mathbb{Z})` of the image of $`\Gamma(N)`, the order of
$`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})/\{\pm 1\}`.

The formula comes from two reductions, valid for $`\operatorname{SL} n` of any size:

* *Prime powers.* The reduction $`\mathbb{Z}/m^r \to \mathbb{Z}/m` is a surjective local
  homomorphism with kernel of order $`m^{r - 1}`. Along such a map the orders of
  $`\operatorname{GL} n` and of the units are multiplied by $`|\ker|^{n^2}` and $`|\ker|`, so that
  of $`\operatorname{SL} n = \ker \det` is multiplied by $`|\ker|^{n^2 - 1}`.
* *Coprime moduli.* By the Chinese remainder theorem
  $`\operatorname{SL} n (\mathbb{Z}/ab\mathbb{Z}) \simeq_{*} \operatorname{SL} n (\mathbb{Z}/a\mathbb{Z}) \times \operatorname{SL} n (\mathbb{Z}/b\mathbb{Z})`
  (a multiplicative isomorphism) for coprime $`a` and $`b`.

Combined with $`|\operatorname{SL}_2(\mathbb{F}_p)| = p (p^2 - 1)` this gives the closed formula,
stated with denominators cleared. At $`N = 0` both sides vanish, since $`\operatorname{SL}(n, R)` is
infinite for an infinite ring $`R` and $`n \ge 2`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.instInfinite`: $`\operatorname{SL}(n, R)` is infinite for
  infinite $`R` and $`n \ge 2`.
* {forward}`Matrix.natCard_SL_eq_natCard_ker_pow_mul`:
  $`|\operatorname{SL} n R| = |\ker f|^{n^2 - 1} \cdot |\operatorname{SL} n S|` for a surjective
  local ring homomorphism $`f \colon R \to S` out of a finite ring.
* {forward}`Matrix.natCard_SL_zmod_pow`:
  $`|\operatorname{SL} n (\mathbb{Z}/m^r)| = m^{(r - 1)(n^2 - 1)} \cdot |\operatorname{SL} n (\mathbb{Z}/m)|`.
* {forward}`Matrix.natCard_SL_zmod_mul`:
  $`|\operatorname{SL} n (\mathbb{Z}/ab)| = |\operatorname{SL} n (\mathbb{Z}/a)| \cdot |\operatorname{SL} n (\mathbb{Z}/b)|`
  for coprime $`a`, $`b`.
* {forward}`Matrix.natCard_SL_zmod_eq_prod_factorization`: the order of
  $`\operatorname{SL} n (\mathbb{Z}/N)` as a product over the prime powers exactly dividing $`N`.
* {forward}`TauCeti.natCard_SL_fin_two`, {forward}`TauCeti.natCard_SL_fin_two_zmod`:
  $`|\operatorname{SL}_2(\mathbb{F}_q)| = q (q^2 - 1)`.
* {forward}`TauCeti.natCard_SL_fin_two_zmod_prime_pow`:
  $`|\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})| = p^{3k - 2} (p^2 - 1)` for $`1 \le k`.
* {forward}`TauCeti.natCard_SL_fin_two_zmod_mul_prod_primeFactors`:
  $`|\operatorname{SL}_2(\mathbb{Z}/N)| = N^3 \prod_{p \mid N} (1 - 1/p^2)`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 (the index of $`\Gamma(N)`).
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- $`\operatorname{SL}(n, R)` is infinite when {lean}`R` is and {lean}`n` has two distinct indices
$`i \ne j`: the transvections $`1 + c E_{ij}` are pairwise distinct. -/
instance instInfinite {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [CommRing R]
    [Infinite R] : Infinite (SpecialLinearGroup n R) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine Infinite.of_injective
    (fun c : R ↦ ⟨Matrix.transvection i j c, det_transvection_of_ne i j hij c⟩) fun a b h ↦ ?_
  simpa [Matrix.transvection, hij] using congrFun (congrFun (congrArg Subtype.val h) i) j

end Matrix.SpecialLinearGroup

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *The order of $`\operatorname{SL} n` along a surjective local homomorphism.* If
{lean}`f : R →+* S` is a surjective homomorphism of commutative rings that reflects units and
{lean}`R` is finite, then
$`|\operatorname{SL} n R| = |\ker f|^{n^2 - 1} \cdot |\operatorname{SL} n S|`. The general linear
groups and the unit groups grow by the factors $`|\ker f|^{n^2}` and $`|\ker f|`, and
$`\operatorname{SL} n` is the kernel of the surjective determinant.
-/
theorem natCard_SL_eq_natCard_ker_pow_mul {R S : Type*} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card (SpecialLinearGroup n R) =
      Nat.card (RingHom.ker f) ^ (Fintype.card n * Fintype.card n - 1) *
        Nat.card (SpecialLinearGroup n S) := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    -- Over the empty index type both special linear groups are trivial.
    simp [Nat.card_unique]
  | inr _ =>
    have := Finite.of_surjective f hf
    have hR := card_SL_mul_card_units (n := n) (R := R)
    rw [natCard_GL_eq_natCard_ker_pow_mul f hf, ← card_SL_mul_card_units (n := n) (R := S),
      f.natCard_units_eq_natCard_ker_mul hf] at hR
    have hn : Fintype.card n * Fintype.card n = (Fintype.card n * Fintype.card n - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by simp [Fintype.card_ne_zero]))).symm
    rw [hn, pow_succ] at hR
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.card_pos (α := RingHom.ker f))
      (Nat.card_pos (α := Sˣ))) ?_
    rw [hR]
    ring

/-- *The order of $`\operatorname{SL} n` over $`\mathbb{Z}/m^r`*: for $`r \ne 0`,
$`|\operatorname{SL} n (\mathbb{Z}/m^r)| = m^{(r - 1)(n^2 - 1)} \cdot |\operatorname{SL} n (\mathbb{Z}/m)|`.
At $`m = 0` both sides are the order of $`\operatorname{SL} n \mathbb{Z}`, which vanishes when the
power of {lean}`m` does, as $`\operatorname{SL} n \mathbb{Z}` is then infinite. -/
theorem natCard_SL_zmod_pow {m r : ℕ} (hr : r ≠ 0) :
    Nat.card (SpecialLinearGroup n (ZMod (m ^ r))) =
      m ^ ((r - 1) * (Fintype.card n * Fintype.card n - 1)) *
        Nat.card (SpecialLinearGroup n (ZMod m)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_pow hr]
    rcases Nat.eq_zero_or_pos ((r - 1) * (Fintype.card n * Fintype.card n - 1)) with h | h
    · rw [h, pow_zero, one_mul]
    · -- a positive exponent forces two distinct indices, so `SL n ℤ` is infinite
      have hn := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.ne')
      have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp <| by
        by_contra hc
        have := Nat.mul_self_le_mul_self (not_lt.mp hc)
        omega
      rw [zero_pow h.ne', zero_mul, Nat.card_eq_zero_of_infinite]
  have : NeZero m := ⟨hm⟩
  have : NeZero (m ^ r) := ⟨pow_ne_zero _ hm⟩
  have := ZMod.isLocalHom_castHom_pow (n := m) hr
  rw [natCard_SL_eq_natCard_ker_pow_mul _ (ZMod.castHom_surjective (dvd_pow_self m hr)),
    ZMod.natCard_ker_castHom m (pow_sub_one_mul hr m) hm, pow_mul]

/-- *The order of $`\operatorname{SL} n (\mathbb{Z}/N)` is multiplicative in $`N`*: for coprime
{lean}`a` and {lean}`b`, the Chinese remainder theorem gives a multiplicative isomorphism between
$`\operatorname{SL} n (\mathbb{Z}/ab)` and
$`\operatorname{SL} n (\mathbb{Z}/a) \times \operatorname{SL} n (\mathbb{Z}/b)`. -/
theorem natCard_SL_zmod_mul {a b : ℕ} (hab : a.Coprime b) :
    Nat.card (SpecialLinearGroup n (ZMod (a * b))) =
      Nat.card (SpecialLinearGroup n (ZMod a)) * Nat.card (SpecialLinearGroup n (ZMod b)) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (SpecialLinearGroup.chineseRemainder n hab).toEquiv

/-- *The order of $`\operatorname{SL} n (\mathbb{Z}/N)`* as a product over the prime factorization
of $`N \ne 0`:
$`|\operatorname{SL} n (\mathbb{Z}/N)| = \prod_{p^k \parallel N} p^{(k - 1)(n^2 - 1)} \cdot |\operatorname{SL} n (\mathbb{F}_p)|`.
-/
theorem natCard_SL_zmod_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    Nat.card (SpecialLinearGroup n (ZMod N)) = N.factorization.prod fun p k ↦
      p ^ ((k - 1) * (Fintype.card n * Fintype.card n - 1)) *
        Nat.card (SpecialLinearGroup n (ZMod p)) := by
  rw [Nat.multiplicative_factorization (fun N ↦ Nat.card (SpecialLinearGroup n (ZMod N)))
    (fun _ _ ↦ natCard_SL_zmod_mul)
    (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩, ⟨1⟩⟩) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact natCard_SL_zmod_pow (Finsupp.mem_support_iff.mp hp)

end Matrix

namespace TauCeti

/-- *The order of $`\operatorname{SL}_2` over a field* $`\mathbb{F}_q` is $`q (q^2 - 1)`. For an
infinite field both sides vanish. -/
theorem natCard_SL_fin_two (F : Type*) [Field F] :
    Nat.card SL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  rcases finite_or_infinite F with _ | _
  · have h := Matrix.card_SL_mul_card_units (n := Fin 2) (R := F)
    rw [natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_units] at h
    refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F))) ?_
    rw [h]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

/-- *The order of $`\operatorname{SL}_2(\mathbb{F}_p)`* is $`p (p^2 - 1)`. -/
theorem natCard_SL_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card SL(2, ZMod p) = p * (p ^ 2 - 1) := by
  rw [natCard_SL_fin_two, Nat.card_zmod]

/-- *The order of $`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})`* for a prime {lean}`p` and
$`1 \le k` is $`p^{3 \cdot k - 2} \cdot (p^2 - 1)`.
-/
theorem natCard_SL_fin_two_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card SL(2, ZMod (p ^ k)) = p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Matrix.natCard_SL_zmod_pow (by omega), Fintype.card_fin, natCard_SL_fin_two_zmod,
    ← mul_assoc, ← pow_succ]
  congr 1; exact congrArg (p ^ ·) (by omega)

/-- *The order of $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})`* is
$`N^3 \prod_{p \mid N} (1 - 1/p^2)`, here with the denominators cleared. At $`N = 0` both sides
vanish, since $`\operatorname{SL}_2(\mathbb{Z})` is infinite. -/
theorem natCard_SL_fin_two_zmod_mul_prod_primeFactors (N : ℕ) :
    Nat.card SL(2, ZMod N) * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.card_eq_zero_of_infinite]
  rw [Matrix.natCard_SL_zmod_eq_prod_factorization hN, Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_mul_distrib]
  rw [show N ^ 3 = (N.factorization.prod (· ^ ·)) ^ 3 by
    rw [Nat.prod_factorization_pow_eq_self hN]]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp))
  rw [natCard_SL_fin_two_zmod, hk, Fintype.card_fin, Nat.add_sub_cancel]
  ring

end TauCeti
