/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Pow
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible roots of $`p` and iterated Frobenius in an integral perfectoid ring

Let $`A` be an integral perfectoid ring ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid`). This file
computes the quotients of $`A` by the roots of $`p`, with no torsion-freeness assumption: $`A` may
have $`p`-torsion or zero divisors. The divisibility criterion holds even for the zero ring, while
the kernel description, the quotient isomorphism and the tower of roots assume that $`p` is not a
unit in $`A`.

* *Roots of $`p` and iterated Frobenius.* If $`\pi \in A` satisfies $`(\pi^{p^n}) = (p)`, then
  $`\pi \mid x` exactly when $`p \mid x^{p^n}`. So $`(\pi)` is the inverse image of the kernel of
  the $`n`-fold Frobenius $`F^n` of $`A / p`, and $`x \mapsto x^{p^n}` is a ring isomorphism
  $`A / (\pi) \simeq_{+*} A / (p)`. This iterates the injectivity of relative Frobenius
  $`A / (\pi) \to A / (\pi^p)`
  ({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_injective`) along $`\pi^{p^k}`,
  $`k < n`; the $`p^n`-th power map is onto because Frobenius on $`A / p` is.
* *A compatible tower of roots of $`p`.* If $`(\pi^p) = (p)`, there is $`t \in A^{\flat}` such that
  the elements $`\pi_n = (t^{1/p^n})^{\sharp}` satisfy $`\pi_0 = t^{\sharp}`, $`\pi_{n+1}^p = \pi_n`
  ({name}`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`), $`(\pi_n^{p^n}) = (p)` and $`\pi_1`
  is a unit multiple of $`\pi`. Thus $`(\pi_n) = (F^n)^{-1}(0)` and
  $`A / (\pi_n) \simeq_{+*} A / (p)` for every $`n`.

Every element of $`A` is a $`p`-th power modulo $`p`
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_natCast_dvd_sub_pow`), hence is
$`x^p + p y^p` modulo $`p^2` ({name}`TauCeti.exists_natCast_sq_dvd_sub_pow_add_natCast_mul_pow`) and
a $`p`-th power modulo $`\pi p` for every $`\pi` with $`\pi^p \mid p`
({name}`TauCeti.exists_mul_natCast_dvd_sub_pow`).

## Main definitions

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.iterateFrobeniusModPEquiv`: for
  $`(\pi^{p^n}) = (p)`, the ring isomorphism $`A / (\pi) \simeq_{+*} A / (p)`, $`x \mapsto x^{p^n}`.

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.dvd_iff_natCast_dvd_pow_pow`: for
  $`(\pi^{p^n}) = (p)`, $`\pi \mid x \leftrightarrow p \mid x^{p^n}`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.span_singleton_eq_comap_ker_iterateFrobenius`:
  for $`(\pi^{p^n}) = (p)`, $`(\pi)` is the inverse image of $`\ker (F^n : A / p \to A / p)`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_frobeniusEquiv_symm`:
  for $`(\pi^p) = (p)`, some $`t \in A^{\flat}` has $`(t^{1/p})^{\sharp}` associated to $`\pi` and
  $`(((t^{1/p^n})^{\sharp})^{p^n}) = (p)` for every $`n`.

## References

* K. Česnavičius, _Purity for the Brauer group_, Remark 4.4.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemmas 3.9 and 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-! ### Roots of $`p` and iterated Frobenius -/

/-- *Roots of {lean}`p` detect divisibility through iterated Frobenius* (Česnavičius, *Purity for
the Brauer group*, Remark 4.4). In an integral perfectoid ring, if $`(\pi^{p^n}) = (p)`, then
$`\pi \mid x` if and only if $`p \mid x^{p^n}`. -/
theorem dvd_iff_natCast_dvd_pow_pow {π : A} {n : ℕ} (hπ : span {π ^ p ^ n} = span {(p : A)})
    {x : A} : π ∣ x ↔ (p : A) ∣ x ^ p ^ n := by
  induction n generalizing π x with
  | zero =>
    simp only [pow_zero, pow_one] at hπ ⊢
    rw [← mem_span_singleton, hπ, mem_span_singleton]
  | succ n ih =>
    have hπp : span {(π ^ p) ^ p ^ n} = span {(p : A)} := by rwa [← pow_mul, ← pow_succ']
    rw [pow_succ' p n, pow_mul, ← ih hπp]
    -- It remains to see that `π ^ p ∣ x ^ p` forces `π ∣ x`: relative Frobenius
    -- `A ⧸ (π) → A ⧸ (π ^ p)` is injective, as `A` is `π`-adically complete.
    have hdvd : π ^ p ^ (n + 1) ∣ (p : A) := mem_span_singleton.mp (hπ ▸ mem_span_singleton_self _)
    have h : π ^ p ∣ (p : A) :=
      (pow_dvd_pow π (Nat.le_self_pow (Nat.succ_ne_zero n) p)).trans hdvd
    have : IsAdicComplete (span {π}) A :=
      .of_span_singleton_pow_eq (pow_ne_zero (n + 1) hp.out.ne_zero) hπ
    exact ⟨(pow_dvd_pow_of_dvd · p),
      (frobeniusModPow_injective_iff h).mp (frobeniusModPow_injective h) x⟩

variable [Fact ¬IsUnit (p : A)]

/-- *The ideal of a root of {lean}`p` is the kernel of iterated Frobenius* (Česnavičius, *Purity for
the Brauer group*, Remark 4.4). In an integral perfectoid ring, if $`(\pi^{p^n}) = (p)`, then
$`(\pi)` is the inverse image in {lean}`A` of the kernel of the {lean}`n`-fold Frobenius of
$`A / p`. -/
theorem span_singleton_eq_comap_ker_iterateFrobenius {π : A} {n : ℕ}
    (hπ : span {π ^ p ^ n} = span {(p : A)}) :
    span {π} = (RingHom.ker (iterateFrobenius (ModP A p) p n)).comap
      (Ideal.Quotient.mk (span {(p : A)})) := by
  ext x
  rw [mem_span_singleton, dvd_iff_natCast_dvd_pow_pow hπ, mem_comap, RingHom.mem_ker,
    iterateFrobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]

/-- *Iterated Frobenius identifies $`A / (\pi)` with $`A / (p)`* (Česnavičius, *Purity for the
Brauer group*, Remark 4.4). In an integral perfectoid ring, if $`(\pi^{p^n}) = (p)`, then
$`x \mapsto x^{p^n}` induces a ring isomorphism $`A / (\pi) \simeq_{+*} A / (p)`
({forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.iterateFrobeniusModPEquiv_mk`). -/
noncomputable def iterateFrobeniusModPEquiv {π : A} {n : ℕ}
    (hπ : span {π ^ p ^ n} = span {(p : A)}) : A ⧸ span {π} ≃+* ModP A p :=
  have hsurj : Function.Surjective
      ((iterateFrobenius (ModP A p) p n).comp (Ideal.Quotient.mk (span {(p : A)}))) := by
    rw [RingHom.coe_comp, coe_iterateFrobenius]
    exact (((surjective_frobenius_modP_iff A).mpr exists_natCast_dvd_sub_pow).iterate n).comp
      Ideal.Quotient.mk_surjective
  (quotEquivOfEq (by rw [span_singleton_eq_comap_ker_iterateFrobenius hπ, RingHom.comap_ker])).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

/-- {name}`iterateFrobeniusModPEquiv` sends the class of {lean}`x` to the class of $`x^{p^n}`. -/
@[simp]
theorem iterateFrobeniusModPEquiv_mk {π : A} {n : ℕ} (hπ : span {π ^ p ^ n} = span {(p : A)})
    (x : A) :
    iterateFrobeniusModPEquiv hπ (Ideal.Quotient.mk (span {π}) x) =
      Ideal.Quotient.mk (span {(p : A)}) (x ^ p ^ n) := by
  simp [iterateFrobeniusModPEquiv, iterateFrobenius_def]

/-- *A compatible tower of roots of {lean}`p` through a given root* (Česnavičius, *Purity for the
Brauer group*, Remark 4.4; Bhatt–Morrow–Scholze, _Integral {lean}`p`-adic Hodge theory_, Lemma 3.9).
In an integral perfectoid ring, if $`(\pi^p) = (p)`, then some $`t \in A^{\flat}` has
$`(t^{1/p})^{\sharp}` a unit multiple of {lean}`π`, and the roots $`\pi_n = (t^{1/p^n})^{\sharp}`
satisfy $`(\pi_n^{p^n}) = (p)` for every $`n`. They are compatible, $`\pi_{n+1}^p = \pi_n`
({name}`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`), so $`(\pi_n)` is the inverse image of
the kernel of $`F^n` on $`A / p` and $`A / (\pi_n) \simeq_{+*} A / (p)`. -/
theorem exists_associated_untilt_frobeniusEquiv_symm {π : A}
    (hπ : span {π ^ p} = span {(p : A)}) :
    ∃ t : PreTilt A p, Associated π ((frobeniusEquiv (PreTilt A p) p).symm t).untilt ∧
      ∀ n : ℕ, span {(((frobeniusEquiv (PreTilt A p) p).symm^[n]) t).untilt ^ p ^ n} =
        span {(p : A)} := by
  have hdvd : π ^ p ∣ (p : A) := mem_span_singleton.mp (hπ ▸ mem_span_singleton_self _)
  have := IsAdicComplete.of_span_singleton_pow_eq (M := A) hp.out.ne_zero hπ
  obtain ⟨ϖ, -, u, hu⟩ := exists_associated_untilt hdvd
  refine ⟨ϖ ^ p, by rw [frobeniusEquiv_symm_pow]; exact ⟨u, hu⟩, fun n ↦ ?_⟩
  rw [PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, map_pow, ← hu, mul_pow,
    span_singleton_mul_right_unit (u.isUnit.pow p), hπ]

end TauCeti.Perfectoid.IsIntegralPerfectoid
