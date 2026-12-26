/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import TauCeti.RingTheory.Polynomial.AdicEvaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted ghost components and the twisted Dwork criterion

Let $`O` be a commutative ring, $`\pi \in O`, and $`Q \in O[X]` a polynomial with $`Q \equiv X^q`
modulo $`\pi`, coefficientwise. Write $`Q_m` for the $`m`-fold iterate of evaluation at $`Q`, so
$`Q_0(a) = a`. For an $`O`-algebra $`A`, the $`n`-th $`Q`-twisted ghost component of a sequence
$`x : \mathbb{N} \to A` is

$`w_{n,Q}(x) = \sum_{i \le n} \pi^i \cdot Q_{n - i}(x_i)`.

For $`Q = X^q` these are the ramified ghost components
{name (scope := "TauCeti.RingTheory.WittVector.Ramified.Ghost")}`TauCeti.ramifiedGhost`
({name (scope := "TauCeti.RingTheory.WittVector.Ramified.Ghost")}`TauCeti.twistedGhost_X_pow`, in
{module -checked}`TauCeti.RingTheory.WittVector.Ramified.Ghost`, which derives the ramified results
below as that special case). In general they satisfy the recursion
$`w_{n+1,Q}(x) = w_{n,Q}(Q(x)) + \pi^{n + 1} x_{n+1}`, in which $`Q` replaces the $`q`-th power map,
and they are natural in $`A`. No additivity or multiplicativity of $`Q` is used. For instance
$`Q = (1 + X)^p - 1` over $`\mathbb{Z}_p` is neither, and for $`Q = X^q + \pi X` the first twisted
ghost is $`w_{1,Q}(x) = x_0^q + \pi x_0 + \pi x_1`.

These are the ghost components of the $`Q`-twisted Witt vectors of Fargues and Fontaine, whose
comparison with the ramified Witt vectors is built from the twisted Dwork criterion in this file
together with its case $`Q = X^q`, the ramified Dwork criterion
{name (scope := "TauCeti.RingTheory.WittVector.Ramified.Ghost")}`TauCeti.exists_ramifiedGhost_eq_iff`.

If moreover $`\pi \mid q`, then $`Q` improves congruences: $`a \equiv b` modulo $`\pi` implies
$`Q_m(a) \equiv Q_m(b)` modulo $`\pi^{m + 1}`, and $`Q(a) \equiv a^q` modulo $`\pi`
({name}`Polynomial.pow_succ_dvd_iterate_aeval_sub` and {name}`Polynomial.dvd_aeval_sub_pow`).
Consequently, for an $`O`-algebra endomorphism $`\sigma` of $`A` lifting $`a \mapsto a^q` modulo
$`\pi`, the twisted ghost image is described by the Dwork congruences
$`y(n + 1) \equiv \sigma(y(n))` modulo $`\pi^{n + 1}`, independently of $`Q`. When $`\pi` is a
nonzerodivisor of $`A`, a sequence is determined by its twisted ghost components.

## Main definitions

* {forward}`TauCeti.twistedGhost`: the twisted ghost component $`w_{n,Q}(x)`,
  for $`\pi`, $`Q`, $`n` and $`x`.

## Main results

* {forward}`TauCeti.twistedGhost_succ`: $`w_{n+1,Q}(x) = w_{n,Q}(Q(x)) + \pi^{n + 1} x_{n+1}`.
* {forward}`TauCeti.map_twistedGhost`: twisted ghost components commute with $`O`-algebra maps.
* {forward}`TauCeti.pow_succ_dvd_twistedGhost_sub_twistedGhost`: $`x_i \equiv y_i` modulo $`\pi` for
  $`i \le n` implies $`w_{n,Q}(x) \equiv w_{n,Q}(y)` modulo $`\pi^{n + 1}`.
* {forward}`TauCeti.twistedGhost_injective`: the twisted ghost map is injective when $`\pi` is a
  nonzerodivisor.
* {forward}`TauCeti.dvd_sub_of_forall_le_pow_succ_dvd_twistedGhost_sub`: conversely, if moreover
  $`\pi` is a nonzerodivisor, $`w_{k,Q}(x) \equiv w_{k,Q}(y)` modulo $`\pi^{k + 1}` for $`k \le n`
  implies $`x_k \equiv y_k` modulo $`\pi` for $`k \le n`.
* {forward}`TauCeti.exists_twistedGhost_eq_iff`: the twisted Dwork criterion for the twisted ghost
  image.

## References

* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge $`p`-adique_,
  Astérisque 406 (2018), §1.2.1, Proposition 1.2.4 and Lemmes 1.2.5–1.2.6.
-/

public section

namespace TauCeti

open Finset Polynomial

section Ghost

variable {O : Type*} [CommRing O] {A B : Type*} [CommRing A] [Algebra O A] [CommRing B]
  [Algebra O B]

/-- The {lean}`n`-th {lean}`Q`-twisted ghost component
$`w_{n,Q}(x) = \sum_{i \le n} \pi^i \cdot Q_{n - i}(x_i)` of a sequence {lean}`x` in an
{lean}`O`-algebra {lean}`A`, where $`Q_m` is the $`m`-fold iterate of evaluation at {lean}`Q`. -/
noncomputable def twistedGhost (π : O) (Q : O[X]) (n : ℕ) (x : ℕ → A) : A :=
  ∑ i ∈ range (n + 1), algebraMap O A π ^ i * (fun a ↦ aeval a Q)^[n - i] (x i)

variable {π : O} {Q : O[X]}

theorem twistedGhost_def (n : ℕ) (x : ℕ → A) :
    twistedGhost π Q n x =
      ∑ i ∈ range (n + 1), algebraMap O A π ^ i * (fun a ↦ aeval a Q)^[n - i] (x i) :=
  (rfl)

@[simp]
theorem twistedGhost_zero (x : ℕ → A) : twistedGhost π Q 0 x = x 0 := by
  simp [twistedGhost_def]

/-- The twisted ghost recursion $`w_{n+1,Q}(x) = w_{n,Q}(Q(x)) + \pi^{n + 1} x_{n+1}`. -/
theorem twistedGhost_succ (n : ℕ) (x : ℕ → A) :
    twistedGhost π Q (n + 1) x =
      twistedGhost π Q n (fun i ↦ aeval (x i) Q) + algebraMap O A π ^ (n + 1) * x (n + 1) := by
  rw [twistedGhost_def, sum_range_succ, twistedGhost_def, Nat.sub_self,
    Function.iterate_zero_apply]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hi)), Function.iterate_succ_apply]

@[simp]
theorem twistedGhost_one (x : ℕ → A) :
    twistedGhost π Q 1 x = aeval (x 0) Q + algebraMap O A π * x 1 := by
  simp [twistedGhost_succ]

/-- The twisted ghost component $`w_{n,Q}(x)` only depends on the coordinates $`x_0, \ldots, x_n`.
-/
theorem twistedGhost_congr {n : ℕ} {x y : ℕ → A} (h : ∀ i ≤ n, x i = y i) :
    twistedGhost π Q n x = twistedGhost π Q n y :=
  sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- Twisted ghost components are natural in the coefficient algebra. -/
@[simp]
theorem map_twistedGhost (f : A →ₐ[O] B) (n : ℕ) (x : ℕ → A) :
    f (twistedGhost π Q n x) = twistedGhost π Q n (fun i ↦ f (x i)) := by
  have hf : Function.Semiconj f (fun a ↦ aeval a Q) (fun b ↦ aeval b Q) :=
    fun a ↦ (aeval_algHom_apply f a Q).symm
  simp only [twistedGhost_def, map_sum, map_mul, map_pow, AlgHom.commutes]
  exact sum_congr rfl fun i _ ↦ congrArg (_ * ·) (hf.iterate_right (n - i) (x i))

end Ghost

section Congruence

variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] {π : O} {Q : O[X]}
  {q : ℕ}

/-- If $`x_i \equiv y_i` modulo {lean}`π` for every $`i \le n`, then $`w_{n,Q}(x) \equiv w_{n,Q}(y)`
modulo $`\pi^{n + 1}`. -/
theorem pow_succ_dvd_twistedGhost_sub_twistedGhost (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) {n : ℕ} {x y : ℕ → A}
    (h : ∀ i ≤ n, algebraMap O A π ∣ x i - y i) :
    algebraMap O A π ^ (n + 1) ∣ twistedGhost π Q n x - twistedGhost π Q n y := by
  rw [twistedGhost_def, twistedGhost_def, ← sum_sub_distrib]
  refine dvd_sum fun i hi ↦ ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [← mul_sub, show n + 1 = i + (n - i + 1) by omega, pow_add]
  exact mul_dvd_mul_left _ (pow_succ_dvd_iterate_aeval_sub hq hQ (h i hi) (n - i))

/-- A lift {lean}`σ` of the {lean}`q`-th power map modulo {lean}`π` agrees with evaluation at
{lean}`Q` modulo {lean}`π`. -/
private theorem dvd_sub_aeval (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q)
    (σ : A →ₐ[O] A) (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (a : A) :
    algebraMap O A π ∣ σ a - aeval a Q := by
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hσ a) (dvd_aeval_sub_pow hQ a)

/-- If $`\pi \mid q`, $`Q \equiv X^q` modulo {lean}`π` and {lean}`σ` lifts $`a \mapsto a^q` modulo
{lean}`π`, then every sequence of twisted ghost components satisfies Dwork's congruence
$`w_{n+1,Q}(x) \equiv \sigma (w_{n,Q}(x))` modulo $`\pi^{n + 1}`. -/
theorem pow_succ_dvd_twistedGhost_succ_sub (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (n : ℕ) (x : ℕ → A) :
    algebraMap O A π ^ (n + 1) ∣ twistedGhost π Q (n + 1) x - σ (twistedGhost π Q n x) := by
  rw [twistedGhost_succ, map_twistedGhost, add_sub_right_comm]
  refine dvd_add (pow_succ_dvd_twistedGhost_sub_twistedGhost hq hQ fun i _ ↦ ?_)
    (dvd_mul_right _ _)
  exact dvd_sub_comm.1 (dvd_sub_aeval hQ σ hσ (x i))

/-- If {lean}`π` is a nonzerodivisor of {lean}`A`, the twisted ghost components
$`w_{0,Q}, \ldots, w_{n,Q}` of a sequence determine its coordinates $`x_0, \ldots, x_n`. -/
theorem eq_of_forall_le_twistedGhost_eq (hπ : algebraMap O A π ∈ nonZeroDivisors A) {n : ℕ}
    {x y : ℕ → A} (h : ∀ k ≤ n, twistedGhost π Q k x = twistedGhost π Q k y) :
    ∀ k ≤ n, x k = y k := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have hle := ih fun k hk ↦ h k (hk.trans n.le_succ)
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact hle k (Nat.lt_succ_iff.1 hk)
    · -- Cancel the common part `w_{n,Q}(Q(x)) = w_{n,Q}(Q(y))` and then the power `π ^ (n + 1)`.
      have h' := h (n + 1) le_rfl
      rw [twistedGhost_succ, twistedGhost_succ,
        twistedGhost_congr fun i hi ↦ congrArg (aeval · Q) (hle i hi), add_right_inj] at h'
      exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hπ _)).1 h'

/-- If {lean}`π` is a nonzerodivisor of {lean}`A`, a sequence is determined by its twisted ghost
components. -/
theorem twistedGhost_injective (hπ : algebraMap O A π ∈ nonZeroDivisors A) :
    Function.Injective fun (x : ℕ → A) n ↦ twistedGhost π Q n x :=
  fun _ _ h ↦ funext fun n ↦
    eq_of_forall_le_twistedGhost_eq hπ (fun k _ ↦ congrFun h k) n le_rfl

/-- Conversely to {name}`pow_succ_dvd_twistedGhost_sub_twistedGhost`, if {lean}`π` is a
nonzerodivisor of {lean}`A` and $`w_{k,Q}(x) \equiv w_{k,Q}(y)` modulo $`\pi^{k + 1}` for every
$`k \le n`, then $`x_k \equiv y_k` modulo {lean}`π` for every $`k \le n`. -/
theorem dvd_sub_of_forall_le_pow_succ_dvd_twistedGhost_sub (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q)
    (hπ : algebraMap O A π ∈ nonZeroDivisors A) {n : ℕ} {x y : ℕ → A}
    (h : ∀ k ≤ n, algebraMap O A π ^ (k + 1) ∣ twistedGhost π Q k x - twistedGhost π Q k y) :
    ∀ k ≤ n, algebraMap O A π ∣ x k - y k := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    have ih := ih fun k hk ↦ h k (hk.trans m.le_succ)
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · exact ih k (Nat.lt_succ_iff.1 hk)
    -- The terms of `w_{m+1,Q}` before the last one agree modulo `π ^ (m + 2)`: they are those of
    -- `w_{m+1,Q}` at the sequences with last coordinate replaced by `0`.
    set π' := algebraMap O A π
    have hlow : π' ^ (m + 2) ∣ twistedGhost π Q m (fun i ↦ aeval (x i) Q) -
        twistedGhost π Q m (fun i ↦ aeval (y i) Q) := by
      have key := pow_succ_dvd_twistedGhost_sub_twistedGhost (n := m + 1) hq hQ
        (x := Function.update x (m + 1) 0) (y := Function.update y (m + 1) 0) fun i hi ↦ by
          rcases hi.lt_or_eq with hi | rfl
          · simpa [Function.update_of_ne hi.ne] using ih i (Nat.lt_succ_iff.1 hi)
          · simp
      have hcongr (z : ℕ → A) :
          twistedGhost π Q m (fun i ↦ aeval (Function.update z (m + 1) 0 i) Q) =
            twistedGhost π Q m (fun i ↦ aeval (z i) Q) :=
        twistedGhost_congr fun i hi ↦ by rw [Function.update_of_ne (by omega)]
      simpa [twistedGhost_succ, hcongr] using key
    have hfull := h (m + 1) le_rfl
    rw [twistedGhost_succ, twistedGhost_succ] at hfull
    have hlast : π' ^ (m + 1) * π' ∣ π' ^ (m + 1) * (x (m + 1) - y (m + 1)) := by
      rw [← pow_succ, mul_sub]
      convert dvd_sub hfull hlow using 1
      ring
    obtain ⟨c, hc⟩ := hlast
    exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors (pow_mem hπ (m + 1))).1
      (hc.trans (mul_assoc _ _ _))⟩

end Congruence

section Dwork

variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] {π : O} {Q : O[X]}
  {q : ℕ}

open scoped Classical in
/-- One step of the recursive construction of a twisted ghost preimage of {lean}`y`: keep the
coordinates $`x_0, \ldots, x_n` and choose $`x_{n+1}` with
$`\pi^{n + 1} x_{n+1} = y_{n+1} - w_{n,Q}(Q(x))`, if possible. -/
private noncomputable def twistedGhostPreimageStep (π : O) (Q : O[X]) (y : ℕ → A) (n : ℕ)
    (x : ℕ → A) : ℕ → A :=
  Function.update x (n + 1) <|
    if h : algebraMap O A π ^ (n + 1) ∣ y (n + 1) - twistedGhost π Q n (fun i ↦ aeval (x i) Q)
    then h.choose else 0

/-- The $`n`-th approximation to a twisted ghost preimage of {lean}`y`. -/
private noncomputable def twistedGhostPreimageAux (π : O) (Q : O[X]) (y : ℕ → A) :
    ℕ → ℕ → A
  | 0 => fun _ ↦ y 0
  | n + 1 => twistedGhostPreimageStep π Q y n (twistedGhostPreimageAux π Q y n)

/-- Later approximations do not change earlier coordinates. -/
private theorem twistedGhostPreimageAux_of_le (y : ℕ → A) {k m : ℕ} (hkm : k ≤ m) :
    twistedGhostPreimageAux π Q y m k = twistedGhostPreimageAux π Q y k k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [twistedGhostPreimageAux, twistedGhostPreimageStep, Function.update_of_ne (by omega), ih]

/-- Under Dwork's congruences, the {lean}`n`-th approximation has {lean}`n`-th twisted ghost
component {lean}`y n`. -/
private theorem twistedGhost_twistedGhostPreimageAux (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) {y : ℕ → A}
    (hy : ∀ n, algebraMap O A π ^ (n + 1) ∣ y (n + 1) - σ (y n)) (n : ℕ) :
    twistedGhost π Q n (twistedGhostPreimageAux π Q y n) = y n := by
  induction n with
  | zero => simp [twistedGhostPreimageAux]
  | succ n ih =>
    rw [twistedGhostPreimageAux]
    set x := twistedGhostPreimageAux π Q y n
    -- `y_{n+1} - w_{n,Q}(Q(x)) = (y_{n+1} - σ (y_n)) + (w_{n,Q}(σ (x)) - w_{n,Q}(Q(x)))` is
    -- divisible by `π ^ (n + 1)`, so the step solves
    -- `π ^ (n + 1) x_{n+1} = y_{n+1} - w_{n,Q}(Q(x))`.
    have hdvd : algebraMap O A π ^ (n + 1) ∣
        y (n + 1) - twistedGhost π Q n (fun i ↦ aeval (x i) Q) := by
      have h := dvd_add (hy n) (pow_succ_dvd_twistedGhost_sub_twistedGhost hq hQ
        (x := fun i ↦ σ (x i)) (y := fun i ↦ aeval (x i) Q)
        fun i _ ↦ dvd_sub_aeval hQ σ hσ (x i))
      rwa [← map_twistedGhost, ih, sub_add_sub_cancel] at h
    simp only [twistedGhostPreimageStep, hdvd, ↓reduceDIte]
    rw [twistedGhost_succ, Function.update_self, ← hdvd.choose_spec,
      twistedGhost_congr fun i hi ↦ by rw [Function.update_of_ne (by omega)], add_sub_cancel]

/-- *The twisted Dwork criterion.* Suppose $`\pi \mid q` in {lean}`A`, $`Q \equiv X^q` modulo
{lean}`π`, and {lean}`σ` is an {lean}`O`-algebra endomorphism of {lean}`A` lifting $`a \mapsto a^q`
modulo {lean}`π`. A sequence {lean}`y` is the sequence of {lean}`Q`-twisted ghost components of some
$`x` if and only if $`y(n + 1) \equiv \sigma(y(n))` modulo $`\pi^{n + 1}` for every $`n`. Neither
completeness nor {lean}`π`-torsion-freeness of {lean}`A` is needed; the latter gives uniqueness of
$`x`, by {name}`twistedGhost_injective`. -/
theorem exists_twistedGhost_eq_iff (hq : algebraMap O A π ∣ (q : A))
    (hQ : Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ q) (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (y : ℕ → A) :
    (∃ x : ℕ → A, ∀ n, twistedGhost π Q n x = y n) ↔
      ∀ n, algebraMap O A π ^ (n + 1) ∣ y (n + 1) - σ (y n) := by
  refine ⟨fun ⟨x, hx⟩ n ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hx, ← hx]
    exact pow_succ_dvd_twistedGhost_succ_sub hq hQ σ hσ n x
  · refine ⟨fun k ↦ twistedGhostPreimageAux π Q y k k, fun n ↦ ?_⟩
    rw [twistedGhost_congr fun i hi ↦ (twistedGhostPreimageAux_of_le y hi).symm]
    exact twistedGhost_twistedGhostPreimageAux hq hQ σ hσ hy n

end Dwork

end TauCeti
