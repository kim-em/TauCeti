/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv

import TauCeti.Algebra.MvPolynomial.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Strongly and weakly divisible values of multivariate polynomials

Let $`f` be a multivariate polynomial over a commutative ring $`R`, let $`a` be a point and let
$`p, q \in R`. Following Poonen and Bhargava, $`q` _strongly divides_ $`f` at $`a` modulo $`p`
({forward}`MvPolynomial.StronglyDvdAt`) if $`q \mid f(a')` for every point $`a'` congruent to $`a`
modulo $`p`, and $`q` _weakly divides_ $`f` at $`a` modulo $`p`
({forward}`MvPolynomial.WeaklyDvdAt`) if $`q \mid f(a)` but $`q` does not strongly divide $`f` at
$`a`. The case of interest is $`R = \mathbb{Z}`, $`p` a prime and $`q = p^j`: for an integral
invariant $`f` on a lattice of coefficient vectors, such as the discriminant of binary forms, the
vectors at which $`p^2` strongly divides $`f` form a union of residue classes modulo $`p`, which a
geometric sieve controls, while the weakly divisible ones are counted by a separate, uniformity
estimate.

Strong divisibility depends only on $`a` modulo $`p`; weak divisibility depends only on $`a` modulo
$`q` when $`p \mid q`. If $`q \mid p` then strong divisibility is just $`q \mid f(a)`, so there is
no weak divisibility; in particular there are no weak multiples of $`p` itself. When $`p` is a
non-zero-divisor, the first-order Taylor expansion
$`f(a + p b) \equiv f(a) + p \sum_i b_i \partial_i f(a)` modulo $`p^2` gives the gradient criterion:
$`p^2` strongly divides $`f` at $`a` if and only if $`p^2 \mid f(a)` and $`p \mid \partial_i f(a)`
for every $`i`. Consequently the reduction of $`a` along any ring homomorphism killing $`p` (such as
$`\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}`) lies on the common zero locus of $`f` and all its partial
derivatives.

## Main definitions

* {forward}`MvPolynomial.StronglyDvdAt` applied to $`f`, $`p`, $`q`, $`a`: $`q \mid f(a')` for every
  $`a'` congruent to $`a` modulo $`p`.
* {forward}`MvPolynomial.WeaklyDvdAt` applied to $`f`, $`p`, $`q`, $`a`: $`q \mid f(a)`, but $`q`
  does not strongly divide $`f` at $`a`.

## Main results

* {forward}`MvPolynomial.stronglyDvdAt_iff`, {forward}`MvPolynomial.weaklyDvdAt_iff`: the defining
  conditions.
* {forward}`MvPolynomial.stronglyDvdAt_iff_forall_add_smul`: strong divisibility in terms of the
  translates $`a + p \cdot b`.
* {forward}`MvPolynomial.stronglyDvdAt_congr`, {forward}`MvPolynomial.weaklyDvdAt_congr`: strong
  divisibility depends only on $`a` modulo $`p`, and weak divisibility only on $`a` modulo $`q` when
  $`p \mid q`.
* {forward}`MvPolynomial.dvd_eval_iff_stronglyDvdAt_or_weaklyDvdAt`: $`q \mid f(a)` exactly when
  $`q` divides $`f` at $`a` strongly or weakly (and never both).
* {forward}`MvPolynomial.stronglyDvdAt_iff_dvd_eval_of_dvd`,
  {forward}`MvPolynomial.not_weaklyDvdAt_of_dvd`: if $`q \mid p`, strong divisibility is
  divisibility of the value, and there is no weak divisibility.
* {forward}`MvPolynomial.stronglyDvdAt_sq_iff`: the gradient criterion for $`p^2`, when $`p` is a
  non-zero-divisor.
* {forward}`MvPolynomial.weaklyDvdAt_sq_iff`,
  {forward}`MvPolynomial.weaklyDvdAt_sq_of_not_dvd_eval_pderiv`: when $`p` is a non-zero-divisor,
  $`p^2` weakly divides $`f` at $`a` exactly when $`p^2 \mid f(a)` and some partial derivative
  $`\partial_i f(a)` is not divisible by $`p`.
* {forward}`MvPolynomial.StronglyDvdAt.eval₂_eq_zero`,
  {forward}`MvPolynomial.StronglyDvdAt.eval₂_pderiv_eq_zero`: modulo $`p`, a point at which $`p^2`
  strongly divides $`f` reduces into the zero locus of $`f` and, when $`p` is a non-zero-divisor,
  of every $`\partial_i f`.

## References

* B. Poonen, _Squarefree values of multivariable polynomials_, Duke Math. J. 118 (2003),
  353–373, §5.
* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, §3.3, (23)–(24) and Lemma 3.6.
* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, §2.6.
-/

public section

namespace MvPolynomial

variable {R S σ : Type*} [CommRing R] [CommSemiring S]

/-- {lean}`q` _strongly divides_ the polynomial {lean}`f` at the point {lean}`a` modulo {lean}`p` if
{lean}`q` divides the value of {lean}`f` at every point congruent to {lean}`a` modulo {lean}`p`,
coordinatewise. For $`R = \mathbb{Z}`, a prime {lean}`p` and $`q = p^j`, this says that {lean}`f` is
strongly a multiple of $`p^j` at {lean}`a`. -/
def StronglyDvdAt (f : MvPolynomial σ R) (p q : R) (a : σ → R) : Prop :=
  ∀ a' : σ → R, (∀ i, p ∣ a' i - a i) → q ∣ eval a' f

/-- {lean}`q` _weakly divides_ the polynomial {lean}`f` at the point {lean}`a` modulo {lean}`p` if
{lean}`q` divides the value $`f(a)` but does not strongly divide {lean}`f` at {lean}`a` modulo
{lean}`p`. -/
def WeaklyDvdAt (f : MvPolynomial σ R) (p q : R) (a : σ → R) : Prop :=
  q ∣ eval a f ∧ ¬ f.StronglyDvdAt p q a

variable {f : MvPolynomial σ R} {p q : R} {a a' : σ → R}

/-- Unfolding lemma for {name}`MvPolynomial.StronglyDvdAt`. -/
theorem stronglyDvdAt_iff :
    f.StronglyDvdAt p q a ↔ ∀ a' : σ → R, (∀ i, p ∣ a' i - a i) → q ∣ eval a' f :=
  Iff.rfl

/-- Unfolding lemma for {name}`MvPolynomial.WeaklyDvdAt`. -/
theorem weaklyDvdAt_iff : f.WeaklyDvdAt p q a ↔ q ∣ eval a f ∧ ¬ f.StronglyDvdAt p q a :=
  Iff.rfl

/-- Strong divisibility at {lean}`a` modulo {lean}`p` is divisibility of the values at all the
translates $`a + p \cdot b`. -/
theorem stronglyDvdAt_iff_forall_add_smul :
    f.StronglyDvdAt p q a ↔ ∀ b : σ → R, q ∣ eval (a + p • b) f := by
  refine ⟨fun h b ↦ h _ fun i ↦ ⟨b i, by simp⟩, fun h a' ha' ↦ ?_⟩
  choose b hb using ha'
  have ha' : a' = a + p • b := funext fun i ↦ by simp [← hb i]
  exact ha' ▸ h b

/-- If {lean}`q` strongly divides {lean}`f` at {lean}`a`, then it divides the value $`f(a)`. -/
theorem StronglyDvdAt.dvd_eval (h : f.StronglyDvdAt p q a) : q ∣ eval a f :=
  h a fun i ↦ by simp

/-- Strong divisibility depends only on the point modulo {lean}`p`. -/
theorem stronglyDvdAt_congr (h : ∀ i, p ∣ a' i - a i) :
    f.StronglyDvdAt p q a' ↔ f.StronglyDvdAt p q a :=
  ⟨fun h' x hx ↦ h' x fun i ↦ by simpa using dvd_sub (hx i) (h i),
    fun h' x hx ↦ h' x fun i ↦ by simpa using dvd_add (hx i) (h i)⟩

/-- Strong divisibility is unchanged by translating the point by {lean}`p` times a vector. -/
@[simp]
theorem stronglyDvdAt_add_smul_iff (b : σ → R) :
    f.StronglyDvdAt p q (a + p • b) ↔ f.StronglyDvdAt p q a :=
  stronglyDvdAt_congr fun i ↦ by simp

/-- If {lean}`q` weakly divides {lean}`f` at {lean}`a`, then it divides the value $`f(a)`. -/
theorem WeaklyDvdAt.dvd_eval (h : f.WeaklyDvdAt p q a) : q ∣ eval a f :=
  h.1

/-- Weak divisibility excludes strong divisibility. -/
theorem WeaklyDvdAt.not_stronglyDvdAt (h : f.WeaklyDvdAt p q a) : ¬ f.StronglyDvdAt p q a :=
  h.2

/-- {lean}`q` divides the value $`f(a)` exactly when it divides {lean}`f` at {lean}`a` strongly or
weakly; by {name}`MvPolynomial.WeaklyDvdAt.not_stronglyDvdAt` the two cases are exclusive. -/
theorem dvd_eval_iff_stronglyDvdAt_or_weaklyDvdAt :
    q ∣ eval a f ↔ f.StronglyDvdAt p q a ∨ f.WeaklyDvdAt p q a :=
  ⟨fun h ↦ (em _).imp_right fun hs ↦ ⟨h, hs⟩, fun h ↦ h.elim StronglyDvdAt.dvd_eval (·.1)⟩

/-- When $`p \mid q`, weak divisibility depends only on the point modulo {lean}`q`. -/
theorem weaklyDvdAt_congr (hpq : p ∣ q) (h : ∀ i, q ∣ a' i - a i) :
    f.WeaklyDvdAt p q a' ↔ f.WeaklyDvdAt p q a := by
  rw [weaklyDvdAt_iff, weaklyDvdAt_iff, stronglyDvdAt_congr fun i ↦ hpq.trans (h i),
    dvd_iff_dvd_of_dvd_sub (dvd_eval_sub_of_forall_dvd_sub f h)]

/-- If $`q \mid p`, then {lean}`q` strongly divides {lean}`f` at {lean}`a` modulo {lean}`p` exactly
when it divides the value $`f(a)`, since all values at points congruent to {lean}`a` modulo
{lean}`p` are congruent modulo {lean}`q`. -/
theorem stronglyDvdAt_iff_dvd_eval_of_dvd (hqp : q ∣ p) :
    f.StronglyDvdAt p q a ↔ q ∣ eval a f :=
  ⟨StronglyDvdAt.dvd_eval, fun h _ ha' ↦
    (dvd_iff_dvd_of_dvd_sub (dvd_eval_sub_of_forall_dvd_sub f fun i ↦ hqp.trans (ha' i))).2 h⟩

/-- {lean}`p` strongly divides {lean}`f` at {lean}`a` modulo {lean}`p` exactly when $`p \mid f(a)`.
-/
@[simp]
theorem stronglyDvdAt_self_iff : f.StronglyDvdAt p p a ↔ p ∣ eval a f :=
  stronglyDvdAt_iff_dvd_eval_of_dvd dvd_rfl

/-- If $`q \mid p`, then {lean}`q` never weakly divides {lean}`f` modulo {lean}`p`: in particular
there are no weak multiples of {lean}`p` itself. -/
theorem not_weaklyDvdAt_of_dvd (hqp : q ∣ p) : ¬ f.WeaklyDvdAt p q a :=
  fun h ↦ h.2 ((stronglyDvdAt_iff_dvd_eval_of_dvd hqp).2 h.1)

/-- *Gradient criterion, necessity.* If {lean}`p` is a non-zero-divisor and $`p^2` strongly divides
{lean}`f` at {lean}`a` modulo {lean}`p`, then {lean}`p` divides every partial derivative
$`\partial_i f(a)`.
-/
theorem StronglyDvdAt.dvd_eval_pderiv (hp : IsLeftRegular p) (h : f.StronglyDvdAt p (p ^ 2) a)
    (i : σ) : p ∣ eval a (pderiv i f) := by
  classical
  rw [stronglyDvdAt_iff_forall_add_smul] at h
  have hsum : ∑ j ∈ f.vars, eval a (pderiv j f) * (Pi.single i 1 : σ → R) j =
      eval a (pderiv i f) := by
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · simp [pderiv_eq_zero_of_notMem_vars hi]
  have htaylor := sq_dvd_eval_add_smul_sub_sum_pderiv f p a (Pi.single i 1 : σ → R)
  rw [hsum] at htaylor
  have hlin := dvd_sub (dvd_sub (h (Pi.single i 1 : σ → R)) (by simpa using h 0)) htaylor
  rw [sub_sub_cancel, sq] at hlin
  exact hp.dvd_cancel_left.1 hlin

/-- *Gradient criterion, sufficiency.* If $`p^2 \mid f(a)` and {lean}`p` divides every partial
derivative $`\partial_i f(a)`, then $`p^2` strongly divides {lean}`f` at {lean}`a` modulo {lean}`p`.
-/
theorem stronglyDvdAt_sq_of_forall_dvd_eval_pderiv (h0 : p ^ 2 ∣ eval a f)
    (hi : ∀ i, p ∣ eval a (pderiv i f)) : f.StronglyDvdAt p (p ^ 2) a := by
  rw [stronglyDvdAt_iff_forall_add_smul]
  intro b
  have hsum : p ^ 2 ∣ p * ∑ j ∈ f.vars, eval a (pderiv j f) * b j := by
    rw [sq]
    exact mul_dvd_mul_left p (Finset.dvd_sum fun j _ ↦ (hi j).mul_right _)
  simpa using dvd_add (dvd_add (sq_dvd_eval_add_smul_sub_sum_pderiv f p a b) hsum) h0

/-- *Gradient criterion.* If {lean}`p` is a non-zero-divisor, then $`p^2` strongly divides {lean}`f`
at {lean}`a` modulo {lean}`p` if and only if $`p^2 \mid f(a)` and {lean}`p` divides every partial
derivative $`\partial_i f(a)`. -/
theorem stronglyDvdAt_sq_iff (hp : IsLeftRegular p) :
    f.StronglyDvdAt p (p ^ 2) a ↔ p ^ 2 ∣ eval a f ∧ ∀ i, p ∣ eval a (pderiv i f) :=
  ⟨fun h ↦ ⟨h.dvd_eval, h.dvd_eval_pderiv hp⟩,
    fun h ↦ stronglyDvdAt_sq_of_forall_dvd_eval_pderiv h.1 h.2⟩

/-- If {lean}`p` is a non-zero-divisor, then $`p^2` weakly divides {lean}`f` at {lean}`a` modulo
{lean}`p` if and only if $`p^2 \mid f(a)` and some partial derivative $`\partial_i f(a)` is not
divisible by {lean}`p`. -/
theorem weaklyDvdAt_sq_iff (hp : IsLeftRegular p) :
    f.WeaklyDvdAt p (p ^ 2) a ↔ p ^ 2 ∣ eval a f ∧ ∃ i, ¬ p ∣ eval a (pderiv i f) := by
  rw [weaklyDvdAt_iff, stronglyDvdAt_sq_iff hp, not_and, not_forall]
  exact and_congr_right fun h ↦ ⟨fun h' ↦ h' h, fun h' _ ↦ h'⟩

/-- If {lean}`p` is a non-zero-divisor, $`p^2 \mid f(a)` and some partial derivative
$`\partial_i f(a)` is not divisible by {lean}`p`, then $`p^2` weakly divides {lean}`f` at {lean}`a`
modulo {lean}`p`. -/
theorem weaklyDvdAt_sq_of_not_dvd_eval_pderiv (hp : IsLeftRegular p) (h0 : p ^ 2 ∣ eval a f)
    {i : σ} (hi : ¬ p ∣ eval a (pderiv i f)) : f.WeaklyDvdAt p (p ^ 2) a :=
  (weaklyDvdAt_sq_iff hp).2 ⟨h0, i, hi⟩

/-- If {lean}`q` strongly divides {lean}`f` at {lean}`a`, then the reduction of {lean}`a` along any
ring homomorphism {lean}`φ` killing {lean}`q` is a zero of {lean}`f`. -/
theorem StronglyDvdAt.eval₂_eq_zero (h : f.StronglyDvdAt p q a) (φ : R →+* S) (hφ : φ q = 0) :
    eval₂ φ (φ ∘ a) f = 0 := by
  obtain ⟨c, hc⟩ := h.dvd_eval
  rw [← eval₂_comp, hc, map_mul, hφ, zero_mul]

/-- If {lean}`p` is a non-zero-divisor and $`p^2` strongly divides {lean}`f` at {lean}`a` modulo
{lean}`p`, then the reduction of {lean}`a` along any ring homomorphism {lean}`φ` killing {lean}`p`
is a zero of every partial derivative of {lean}`f`. Together with
{name}`MvPolynomial.StronglyDvdAt.eval₂_eq_zero`, the reduction of {lean}`a` lies on the common zero
locus of {lean}`f` and its partial derivatives. -/
theorem StronglyDvdAt.eval₂_pderiv_eq_zero (hp : IsLeftRegular p)
    (h : f.StronglyDvdAt p (p ^ 2) a) (φ : R →+* S) (hφ : φ p = 0) (i : σ) :
    eval₂ φ (φ ∘ a) (pderiv i f) = 0 :=
  (stronglyDvdAt_self_iff.2 (h.dvd_eval_pderiv hp i)).eval₂_eq_zero φ hφ

end MvPolynomial
