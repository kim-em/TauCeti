/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Prime.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordered products over a prime factorisation

$`\prod_{p \mid n} f(p, \operatorname{factorization}(n)(p))` multiplies the blocks
$`f(p, \operatorname{factorization}(n)(p))` over the primes dividing $`n`. Being a
{name}`Finsupp.prod` it asks for a {name}`CommMonoid`: a {name}`Finsupp` records no order on its
support, so the product is only well defined once the factors commute.

{forward_lean}`(TauCeti.Nat.primePowerProd f n : ℕ)` multiplies the same blocks in a fixed order —
least prime first — and so asks only for {name}`One` and {name}`Mul`. Each step peels
{forward_lean}`Nat.minFac n` together with its whole multiplicity, and recurses on
{forward_lean}`ordCompl[n.minFac] n`. Both $`n = 0` and $`n = 1` give the empty product.

The ordering is not the point; the weakened typeclass is. A monoid that happens to be commutative
without carrying a {name}`CommMonoid` _instance_ — a Hecke ring whose commutativity is a theorem
rather than a structure field, say — cannot form
$`\prod_{p \mid n} f(p, \operatorname{factorization}(n)(p))` at all, and this is what it forms
instead.
{forward (full := TauCeti.Nat.primePowerProd_eq_factorization_prod)}`primePowerProd_eq_factorization_prod`
records that nothing is lost: as soon as a {name}`CommMonoid` instance is available the two agree.

Neither associativity nor a unit law enters the definition — the bracketing is fixed — so it is
stated at {name}`One` plus {name}`Mul`, in the same spirit as {name}`List.prod`, which Lean defines
at {name}`Mul` plus {name}`One`. {name}`mul_one` is needed once, to collapse the single block of a
prime power. Associativity enters with the multiplicativity on coprime arguments, which is stated in
a {name}`Monoid` under the hypothesis it actually uses — each block of $`n` commutes with the blocks
of $`m` at larger primes, the pairs that merging the two increasing sequences has to exchange — so
that the monoid of the previous paragraph can use it. Only the {name}`Finsupp.prod` comparison needs
the full {name}`CommMonoid`.

## Main definitions

* {forward}`TauCeti.Nat.primePowerProd`: the product of $`f(p, \operatorname{factorization}(n)(p))`
  over the primes of $`n`, taken in increasing order of prime.

## Main results

* {forward}`TauCeti.Nat.primePowerProd_of_one_lt`: the peeling step, as a rewriting rule.
* {forward}`TauCeti.Nat.primePowerProd_prime_pow`: on a prime power the product is a single block;
  {forward}`TauCeti.Nat.primePowerProd_prime` is the same at a bare prime.
* {forward}`Commute.primePowerProd_right`: an element commuting with every block commutes with the
  ordered product.
* {forward}`TauCeti.Nat.primePowerProd_mul_of_coprime`: multiplicativity on coprime arguments, given
  that each block of $`n` commutes with the blocks of $`m` at larger primes.
* {forward}`TauCeti.Nat.primePowerProd_eq_factorization_prod`: in a {name}`CommMonoid` it is
  $`\prod_{p \mid n} f(p, \operatorname{factorization}(n)(p))`.

## Implementation notes

The definition is {name}`Nat.recOnPrimePow`, which already performs the least-prime-power
decomposition this product runs over. That recursor is {attr}`@[elab_as_elim]` and mathlib states no
computation rules for it, so the three equations
{forward (full := TauCeti.Nat.primePowerProd_zero)}`primePowerProd_zero`,
{forward (full := TauCeti.Nat.primePowerProd_one)}`primePowerProd_one` and
{forward (full := TauCeti.Nat.primePowerProd_of_one_lt)}`primePowerProd_of_one_lt` are proved by
unfolding it and {name}`Nat.strongRec` once. Everything after them goes through those equations and
never through the body again.

Coprime multiplicativity is a strong induction on $`m \cdot n`. The least prime of $`m \cdot n` lies
in exactly one of the factors, and the peeling step splits off its block. When it lies in $`m` the
induction hypothesis and the peeling step for $`m` already give the answer. When it lies in $`n` its
block comes out ahead of the whole of {forward_lean (ns := TauCeti.Nat)}`(primePowerProd f m : ℕ)`;
it sits below every prime of $`m`, so the commutation hypothesis moves it past that product — the
one place the hypothesis is used — and the peeling step for $`n` reassembles
{forward_lean (ns := TauCeti.Nat)}`(primePowerProd f n : ℕ)`.

## Provenance

Adapted from AINTLIB (see References): the source's ordered product and its six companion lemmas,
which sit in a Hecke file inside the source's namespace for the unified $`\mathrm{GL}_2` Hecke
rings. They are combinatorics about {name}`Nat.minFac` carrying no Hecke content, so they are lifted
here. The source asks {name}`Monoid`/{name}`CommMonoid` and writes the recursion out by hand; here
the classes are weakened to {name}`One` plus {name}`Mul`, the recursion is routed through mathlib's
{name}`Nat.recOnPrimePow`, the coprime multiplicativity is proved in a {name}`Monoid` from the
commutation of the block pairs that merging exchanges instead of being read off the
{name}`Finsupp.prod` comparison, and that comparison is stated for every $`n` rather than only for
$`n \ne 0`. The comparison is private in the source and is exposed here, since it is the statement
tying the definition to mathlib's idiom.

## References

* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), Apache-2.0, commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f],
  [LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean][Gamma0RingDn]
  (in the projects directory), lines 111-184.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[Gamma0RingDn]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean
-/

public section

namespace TauCeti

namespace Nat

variable {M : Type*}

section MulOne

variable [One M] [Mul M]

/-- The product of the blocks $`f(p, \operatorname{factorization}(n)(p))` over the primes $`p`
dividing $`n`, taken in increasing order of $`p`: each step peels off the least prime factor of $`n`
together with its whole multiplicity. The empty product $`1` is returned at $`n = 1`, and at
$`n = 0` as a junk value — $`0` has no factorisation to run over.

Only {lean}`One M` and {lean}`Mul M` are asked, which is the whole point of the definition; see
{forward}`primePowerProd_eq_factorization_prod` for the agreement with
$`\prod_{p \mid n} f(p, \operatorname{factorization}(n)(p))` when {lean}`M` is commutative. -/
noncomputable def primePowerProd (f : ℕ → ℕ → M) : ℕ → M :=
  Nat.recOnPrimePow 1 1 fun _ p v _ _ _ ih ↦ f p v * ih

@[simp]
theorem primePowerProd_zero (f : ℕ → ℕ → M) : primePowerProd f 0 = 1 := by
  unfold primePowerProd Nat.recOnPrimePow
  rw [Nat.strongRec_eq]

@[simp]
theorem primePowerProd_one (f : ℕ → ℕ → M) : primePowerProd f 1 = 1 := by
  unfold primePowerProd Nat.recOnPrimePow
  rw [Nat.strongRec_eq]

/-- *The peeling step*: for $`1 < n` the ordered product splits off the block at {lean}`n.minFac`,
leaving the ordered product over {lean}`ordCompl[n.minFac] n`. -/
theorem primePowerProd_of_one_lt (f : ℕ → ℕ → M) {n : ℕ} (hn : 1 < n) : primePowerProd f n =
    f n.minFac (n.factorization n.minFac) *
      primePowerProd f (n / n.minFac ^ n.factorization n.minFac) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold primePowerProd Nat.recOnPrimePow
  rw [Nat.strongRec_eq]
  rfl

/-- The peeling step for a product $`k = m \cdot n` whose least prime {lean}`p` does not divide
{lean}`n`: the block split off is the block of {lean}`m` at {lean}`p`, and what remains is the
product over {lean}`ordCompl[p] m * n`. Stated with {lean}`k` free so that either factor of
$`m \cdot n` can play {lean}`m`. -/
private theorem primePowerProd_of_minFac_not_dvd (f : ℕ → ℕ → M) {k m n p : ℕ} (h1 : 1 < k)
    (hp : k.minFac = p) (hk : k = m * n) (hn : ¬p ∣ n) :
    primePowerProd f k = f p (m.factorization p) * primePowerProd f (ordCompl[p] m * n) := by
  subst hk
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hn0 : n ≠ 0 := by rintro rfl; simp at h1
  have hblock : (m * n).factorization p = m.factorization p := by
    rw [Nat.factorization_mul hm0 hn0, add_apply, Nat.factorization_eq_zero_of_not_dvd hn,
      add_zero]
  have hcompl : ordCompl[p] (m * n) = ordCompl[p] m * n := by
    rw [Nat.ordCompl_mul,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n (hp ▸ Nat.minFac_prime h1.ne')).2 (Or.inr hn)]
  rw [primePowerProd_of_one_lt f h1, hp, hcompl, hblock]

end MulOne

section MulOneClass

variable [MulOneClass M]

/-- On a prime power the product is a single block: {lean}`primePowerProd f (p ^ v) = f p v`. The
hypothesis $`v \ne 0` is needed — at $`v = 0` the left-hand side is the empty product $`1` while the
right-hand side is {lean}`f p 0`, and nothing forces those to agree. -/
@[simp]
theorem primePowerProd_prime_pow (f : ℕ → ℕ → M) {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : v ≠ 0) :
    primePowerProd f (p ^ v) = f p v := by
  simpa [hp.pow_minFac hv, hp.factorization_self, Nat.div_self (pow_pos hp.pos v)]
    using primePowerProd_of_one_lt f (Nat.one_lt_pow hv hp.one_lt)

/-- At a prime the product is the single block {lean}`f p 1`: the case $`v = 1` of
{name}`primePowerProd_prime_pow`, stated separately because a bare prime is not syntactically a
power, so that lemma cannot fire on it. -/
@[simp]
theorem primePowerProd_prime (f : ℕ → ℕ → M) {p : ℕ} (hp : p.Prime) :
    primePowerProd f p = f p 1 := by
  simpa using primePowerProd_prime_pow f hp one_ne_zero

end MulOneClass

section Monoid

variable [Monoid M]

/-- An element commuting with every block of {lean}`n` commutes with their ordered product. -/
theorem _root_.Commute.primePowerProd_right (f : ℕ → ℕ → M) {x : M} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, Commute x (f p (n.factorization p))) :
    Commute x (primePowerProd f n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 1 < n
    · rw [primePowerProd_of_one_lt f hn]
      have hmin := minFac_mem_primeFactors_iff.2 hn
      refine (h _ hmin).mul_right (ih _ (ordCompl_lt_self_iff.2 hmin) ?_)
      intro q hq
      rw [Nat.primeFactors_ordCompl, Finset.mem_erase] at hq
      simpa only [Nat.factorization_ordCompl, Finsupp.erase_ne hq.1] using h q hq.2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (not_lt.1 hn) with rfl | rfl <;> simp

/-- The case of {forward}`primePowerProd_mul_of_coprime` in which the least prime {lean}`p` of
$`m \cdot n` lies in {lean}`m`, given the induction hypothesis for smaller products: the peeling
step splits off the block of {lean}`m` at {lean}`p`, the induction hypothesis splits the product
over {lean}`ordCompl[p] m * n`, and the peeling step for {lean}`m` reassembles
{lean}`primePowerProd f m`. No commutation is involved. -/
private theorem primePowerProd_mul_of_minFac_dvd_left (f : ℕ → ℕ → M) {m n p : ℕ}
    (hmn : m.Coprime n) (h1 : 1 < m * n) (hp : (m * n).minFac = p) (hpm : p ∣ m)
    (ih : ∀ {m' n' : ℕ}, m' * n' < m * n → m'.Coprime n' →
      (∀ q ∈ m'.primeFactors, ∀ r ∈ n'.primeFactors, r < q →
        Commute (f q (m'.factorization q)) (f r (n'.factorization r))) →
      primePowerProd f (m' * n') = primePowerProd f m' * primePowerProd f n')
    (hf : ∀ q ∈ m.primeFactors, ∀ r ∈ n.primeFactors, r < q →
      Commute (f q (m.factorization q)) (f r (n.factorization r))) :
    primePowerProd f (m * n) = primePowerProd f m * primePowerProd f n := by
  have hrp : p.Prime := hp ▸ Nat.minFac_prime h1.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hn0 : n ≠ 0 := by rintro rfl; simp at h1
  have hpn : ¬p ∣ n := hrp.coprime_iff_not_dvd.1 (hmn.coprime_dvd_left hpm)
  have hm1 : 1 < m := hrp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm)
  have hmin : m.minFac = p :=
    le_antisymm (Nat.minFac_le_of_dvd hrp.two_le hpm)
      (hp ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime hm1.ne').two_le (m.minFac_dvd.mul_right n))
  have hih : primePowerProd f (ordCompl[p] m * n) =
      primePowerProd f (ordCompl[p] m) * primePowerProd f n :=
    ih (Nat.mul_lt_mul_of_pos_right (ordCompl_lt_self_iff.2 (hrp.mem_primeFactors hpm hm0))
        (Nat.pos_of_ne_zero hn0))
      (Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd m p) hmn) fun q hq r hr hlt ↦ by
        rw [Nat.primeFactors_ordCompl, Finset.mem_erase] at hq
        simpa only [Nat.factorization_ordCompl, Finsupp.erase_ne hq.1] using
          hf q hq.2 r hr hlt
  calc primePowerProd f (m * n)
      = f p (m.factorization p) * primePowerProd f (ordCompl[p] m * n) :=
        primePowerProd_of_minFac_not_dvd f h1 hp rfl hpn
    _ = f p (m.factorization p) * primePowerProd f (ordCompl[p] m) * primePowerProd f n := by
        rw [hih, mul_assoc]
    _ = primePowerProd f m * primePowerProd f n := by
        rw [← hmin, ← primePowerProd_of_one_lt f hm1]

/-- The case of {forward}`primePowerProd_mul_of_coprime` in which the least prime {lean}`p` of
$`m \cdot n` lies in {lean}`n`, given the induction hypothesis for smaller products: the peeling
step splits off the block of {lean}`n` at {lean}`p` ahead of everything, the induction hypothesis
splits the product over {lean}`m * ordCompl[p] n`, and since {lean}`p` lies below every prime of
{lean}`m` the commutation hypothesis moves that block past {lean}`primePowerProd f m`, where the
peeling step for {lean}`n` reassembles {lean}`primePowerProd f n`. -/
private theorem primePowerProd_mul_of_minFac_dvd_right (f : ℕ → ℕ → M) {m n p : ℕ}
    (hmn : m.Coprime n) (h1 : 1 < m * n) (hp : (m * n).minFac = p) (hpn : p ∣ n)
    (ih : ∀ {m' n' : ℕ}, m' * n' < m * n → m'.Coprime n' →
      (∀ q ∈ m'.primeFactors, ∀ r ∈ n'.primeFactors, r < q →
        Commute (f q (m'.factorization q)) (f r (n'.factorization r))) →
      primePowerProd f (m' * n') = primePowerProd f m' * primePowerProd f n')
    (hf : ∀ q ∈ m.primeFactors, ∀ r ∈ n.primeFactors, r < q →
      Commute (f q (m.factorization q)) (f r (n.factorization r))) :
    primePowerProd f (m * n) = primePowerProd f m * primePowerProd f n := by
  have hrp : p.Prime := hp ▸ Nat.minFac_prime h1.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at h1
  have hn0 : n ≠ 0 := by rintro rfl; simp at h1
  have hpm : ¬p ∣ m := hrp.coprime_iff_not_dvd.1 (hmn.symm.coprime_dvd_left hpn)
  have hn1 : 1 < n := hrp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
  have hmin : n.minFac = p :=
    le_antisymm (Nat.minFac_le_of_dvd hrp.two_le hpn)
      (hp ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime hn1.ne').two_le (n.minFac_dvd.mul_left m))
  have hmem : p ∈ n.primeFactors := hrp.mem_primeFactors hpn hn0
  have hih : primePowerProd f (m * ordCompl[p] n) =
      primePowerProd f m * primePowerProd f (ordCompl[p] n) :=
    ih (Nat.mul_lt_mul_of_pos_left (ordCompl_lt_self_iff.2 hmem) (Nat.pos_of_ne_zero hm0))
      (hmn.coprime_dvd_right (Nat.ordCompl_dvd n p)) fun q hq r hr hlt ↦ by
        rw [Nat.primeFactors_ordCompl, Finset.mem_erase] at hr
        simpa only [Nat.factorization_ordCompl, Finsupp.erase_ne hr.1] using
          hf q hq r hr.2 hlt
  -- `p` is the least prime of `m * n` and is prime to `m`, so it lies below every prime of `m`
  have hlt : ∀ q ∈ m.primeFactors, p < q := fun q hq ↦ by
    obtain ⟨hq, hqm, -⟩ := Nat.mem_primeFactors.1 hq
    exact lt_of_le_of_ne (hp ▸ Nat.minFac_le_of_dvd hq.two_le (hqm.mul_right n))
      (by rintro rfl; exact hpm hqm)
  have hcomm : Commute (f p (n.factorization p)) (primePowerProd f m) :=
    Commute.primePowerProd_right f fun q hq ↦
      (hf q hq p hmem (hlt q hq)).symm
  calc primePowerProd f (m * n)
      = f p (n.factorization p) * primePowerProd f (m * ordCompl[p] n) := by
        rw [primePowerProd_of_minFac_not_dvd f h1 hp (mul_comm m n) hpm,
          mul_comm (ordCompl[p] n) m]
    _ = f p (n.factorization p) * (primePowerProd f m * primePowerProd f (ordCompl[p] n)) := by
        rw [hih]
    _ = primePowerProd f m * (f p (n.factorization p) * primePowerProd f (ordCompl[p] n)) :=
        hcomm.left_comm _
    _ = primePowerProd f m * primePowerProd f n := by
        rw [← hmin, ← primePowerProd_of_one_lt f hn1]

/-- *Multiplicativity on coprime arguments.* When {lean}`m` and {lean}`n` share no prime, the blocks
of $`m \cdot n` are the blocks of {lean}`m` together with those of {lean}`n`, interleaved by size;
sorting them into the blocks of {lean}`m` followed by those of {lean}`n` moves each block of
{lean}`n` past the blocks of {lean}`m` at larger primes, and those are the only pairs asked to
commute. In a {name}`CommMonoid` it is discharged by a function ignoring its five arguments and
returning {name}`Commute.all`. -/
theorem primePowerProd_mul_of_coprime (f : ℕ → ℕ → M) {m n : ℕ} (hmn : m.Coprime n)
    (hf : ∀ p ∈ m.primeFactors, ∀ q ∈ n.primeFactors, q < p →
      Commute (f p (m.factorization p)) (f q (n.factorization q))) :
    primePowerProd f (m * n) = primePowerProd f m * primePowerProd f n := by
  obtain ⟨k, hk⟩ : ∃ k, m * n = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing m n with
  | _ k ih =>
  subst hk
  by_cases h1 : 1 < m * n
  swap
  · obtain h0 | h0 : m * n = 0 ∨ m * n = 1 := by omega
    · rcases Nat.mul_eq_zero.1 h0 with rfl | rfl
      · simp [(Nat.coprime_zero_left _).1 hmn]
      · simp [(Nat.coprime_zero_right _).1 hmn]
    · obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 :=
        ⟨Nat.eq_one_of_mul_eq_one_right h0, Nat.eq_one_of_mul_eq_one_left h0⟩
      simp
  rcases (Nat.minFac_prime h1.ne').dvd_mul.1 (Nat.minFac_dvd _) with hr | hr
  · exact primePowerProd_mul_of_minFac_dvd_left f hmn h1 rfl hr
      (fun hlt hc hf' ↦ ih _ hlt hc hf' rfl) hf
  · exact primePowerProd_mul_of_minFac_dvd_right f hmn h1 rfl hr
      (fun hlt hc hf' ↦ ih _ hlt hc hf' rfl) hf

end Monoid

section CommMonoid

variable [CommMonoid M]

/-- Once the factors commute the ordering is invisible and the ordered product is the
{name}`Finsupp.prod` over the factorisation. Unconditional in {lean}`n`, so it rewrites without a
side goal: at $`n = 0` both sides are $`1`, the left as the junk value and the right because
{lean}`Nat.factorization 0 = 0` has empty support. -/
@[simp]
theorem primePowerProd_eq_factorization_prod (f : ℕ → ℕ → M) (n : ℕ) :
    primePowerProd f n = n.factorization.prod f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : 1 < n
    · have hmin := minFac_mem_primeFactors_iff.2 h1
      calc primePowerProd f n
          = f n.minFac (n.factorization n.minFac) *
              primePowerProd f (ordCompl[n.minFac] n) := primePowerProd_of_one_lt f h1
        _ = f n.minFac (n.factorization n.minFac) *
              (n.factorization.erase n.minFac).prod f := by
            rw [ih _ (ordCompl_lt_self_iff.2 hmin), Nat.factorization_ordCompl]
        _ = n.factorization.prod f :=
            Finsupp.mul_prod_erase _ _ _ (by simpa only [Nat.support_factorization] using hmin)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (not_lt.1 h1) with rfl | rfl <;> simp

/-- *Splitting the assembly at a prime-power part*: {lean}`primePowerProd f m` is its
{lean}`p`-block $`\operatorname{primePowerProd}(f, p^{v_p(m)})` times the assembly over
{lean}`ordCompl[p] m`. At $`m = 0` all three products are $`1`; for nonprime {lean}`p` its exponent
is zero and the first factor is $`1`. -/
theorem primePowerProd_eq_ordProj_mul_ordCompl (f : ℕ → ℕ → M) (p : ℕ) {m : ℕ} :
    primePowerProd f m =
      primePowerProd f (p ^ m.factorization p) * primePowerProd f (ordCompl[p] m) := by
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]
  by_cases hm : m = 0
  · simp [hm]
  have hm_eq : m = p ^ m.factorization p * ordCompl[p] m :=
    (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  conv_lhs => rw [hm_eq]
  exact primePowerProd_mul_of_coprime f
    ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl hp hm)).pow_left _)
    fun _ _ _ _ _ ↦ Commute.all _ _

end CommMonoid

end Nat

end TauCeti
