/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.DvdSequence
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility, coprimality, and strong divisibility of Lucas sequences

Every Lucas sequence of the first kind $`\operatorname{lucasU}(P, Q)` over a commutative ring $`R`
is a divisibility sequence ({forward}`TauCeti.isDvdSequence_lucasU`), with no coprimality or
nonvanishing hypothesis on $`P` and $`Q`: if $`m \mid n`, then
$`\operatorname{lucasU}(P, Q, m) \mid \operatorname{lucasU}(P, Q, n)` via the explicit quotient
$`\operatorname{lucasU}(\operatorname{lucasV}(P, Q, m), Q^m, n / m)` from
{name}`TauCeti.lucasU_mul`.

When {forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q`, consecutive terms
$`\operatorname{lucasU}(P, Q, n + 1)` and $`\operatorname{lucasU}(P, Q, n)` are coprime and
$`\operatorname{lucasU}(P, Q, n + 1)` is coprime to $`Q`
({forward}`TauCeti.isCoprime_lucasU_succ_lucasU`, {forward}`TauCeti.isCoprime_lucasU_succ_left`);
conversely, either family of coprimality assertions forces
{forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q`. Combining those coprimality laws with the
addition formula {name}`TauCeti.lucasU_add_add_one` runs the Euclidean algorithm on ideal spans,
proving the ring-level strong divisibility law
{forward_lean (ns := TauCeti)}`Ideal.span {lucasU (P : ℤ) Q m, lucasU P Q n} = Ideal.span {lucasU P Q (m.gcd n)}`
({forward}`TauCeti.span_pair_lucasU`) in every commutative ring.

In any commutative ring with a {name}`DecompositionMonoid` structure, the parallel
{name}`IsRelPrime` laws ({forward}`TauCeti.isRelPrime_lucasU_succ_left`,
{forward}`TauCeti.isRelPrime_lucasU_succ_lucasU`) and Euclidean reduction on common divisors yield
the characterization
{forward_lean (ns := TauCeti)}`(d : ℤ) ∣ lucasU P Q (m.gcd n) ↔ d ∣ lucasU P Q m ∧ d ∣ lucasU P Q n`
({forward}`TauCeti.dvd_lucasU_gcd_iff`) and relative primality at coprime indices
({forward}`TauCeti.isRelPrime_lucasU_of_coprime`). Specializing to a {name}`GCDMonoid` gives
{forward_lean (ns := TauCeti)}`Associated (GCDMonoid.gcd (lucasU (P : ℤ) Q m) (lucasU P Q n)) (lucasU P Q (m.gcd n))`
({forward}`TauCeti.associated_gcd_lucasU`), to a {name}`NormalizedGCDMonoid` gives
{forward_lean (ns := TauCeti)}`GCDMonoid.gcd (lucasU (P : ℤ) Q m) (lucasU P Q n) = normalize (lucasU P Q (m.gcd n))`
({forward}`TauCeti.gcd_lucasU_eq_normalize`), and over $`\mathbb{Z}` gives the headline theorem
{forward_lean (ns := TauCeti)}`Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs`
({forward}`TauCeti.gcd_lucasU`), together with the sharp characterization
{forward_lean (ns := TauCeti)}`Nat.IsStrongDvdSequence (fun n ↦ (lucasU (P : ℤ) Q n).natAbs) ↔ IsCoprime P Q`
({forward}`TauCeti.isStrongDvdSequence_natAbs_lucasU_iff`).

## Main results

* {forward}`TauCeti.lucasU_dvd_of_dvd`, {forward}`TauCeti.isDvdSequence_lucasU`:
  $`\operatorname{lucasU}(P, Q)` is a divisibility sequence over every commutative ring.
* {forward}`TauCeti.isCoprime_lucasU_succ_left`,
  {forward}`TauCeti.forall_isCoprime_lucasU_succ_left_iff`: $`\operatorname{lucasU}(P, Q, n + 1)` is
  coprime to $`Q` for all $`n` if and only if {forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q`.
* {forward}`TauCeti.isCoprime_lucasU_succ_lucasU`,
  {forward}`TauCeti.forall_isCoprime_lucasU_succ_lucasU_iff`: consecutive terms of
  $`\operatorname{lucasU}(P, Q)` are coprime for all $`n` if and only if
  {forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q`.
* {forward}`TauCeti.span_pair_lucasU`: for coprime $`P` and $`Q` in any commutative ring,
  {forward_lean (ns := TauCeti)}`Ideal.span {lucasU (P : ℤ) Q m, lucasU P Q n} = Ideal.span {lucasU P Q (m.gcd n)}`.
* {forward}`TauCeti.isCoprime_lucasU_of_coprime`: if
  {forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q` and
  {forward_lean (ns := TauCeti)}`(m : ℕ).Coprime n`, then
  {forward_lean (ns := TauCeti)}`IsCoprime (lucasU (P : ℤ) Q m) (lucasU P Q n)`.
* {forward}`TauCeti.isRelPrime_lucasU_succ_left`,
  {forward}`TauCeti.forall_isRelPrime_lucasU_succ_left_iff`,
  {forward}`TauCeti.isRelPrime_lucasU_succ_lucasU`,
  {forward}`TauCeti.forall_isRelPrime_lucasU_succ_lucasU_iff`: parallel {name}`IsRelPrime`
  characterizations in any commutative ring with {name}`DecompositionMonoid`.
* {forward}`TauCeti.dvd_lucasU_gcd_iff`, {forward}`TauCeti.isRelPrime_lucasU_of_coprime`:
  common-divisor strong divisibility and coprime-index relative primality under
  {forward_lean (ns := TauCeti)}`IsRelPrime (P : ℤ) Q` in a {name}`DecompositionMonoid`.
* {forward}`TauCeti.associated_gcd_lucasU`, {forward}`TauCeti.gcd_lucasU_eq_normalize`: GCD strong
  divisibility for relatively prime $`P` and $`Q` in any commutative {name}`GCDMonoid` and
  {name}`NormalizedGCDMonoid`.
* {forward}`TauCeti.gcd_lucasU`: for coprime $`P Q : \mathbb{Z}`,
  {forward_lean (ns := TauCeti)}`Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs`.
* {forward}`TauCeti.isStrongDvdSequence_natAbs_lucasU_iff`:
  {forward_lean (ns := TauCeti)}`fun n ↦ (lucasU (P : ℤ) Q n).natAbs` is a strong divisibility
  sequence if and only if {forward_lean (ns := TauCeti)}`IsCoprime (P : ℤ) Q`.

## References

* R. D. Carmichael, _On the numerical factors of the arithmetic forms αⁿ ± βⁿ_, Annals of
  Mathematics (2) *15* (1913), 30–48, Section 2, Theorems I, IV, and VI.
* P. Bala, _Divisibility sequences from strong divisibility sequences_, OEIS A238600 note (2014),
  Section 2, Proposition 2.2, and Appendix, Propositions A2 and A3.
-/

public section

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Divisibility sequence property -/

/-- {lean}`lucasU P Q m` divides {lean}`lucasU P Q (m * n)` in every commutative ring, with no
hypothesis on {lean}`P` or {lean}`Q`. -/
theorem lucasU_dvd_lucasU_mul (P Q : R) (m n : ℕ) :
    lucasU P Q m ∣ lucasU P Q (m * n) :=
  ⟨lucasU (lucasV P Q m) (Q ^ m) n, lucasU_mul P Q m n⟩

/-- If $`m \mid n`, then {lean}`lucasU P Q m ∣ lucasU P Q n` in every commutative ring. -/
theorem lucasU_dvd_of_dvd (P Q : R) {m n : ℕ} (h : m ∣ n) :
    lucasU P Q m ∣ lucasU P Q n := by
  obtain ⟨k, rfl⟩ := h
  exact lucasU_dvd_lucasU_mul P Q m k

/-- *Every Lucas sequence of the first kind is a divisibility sequence.* -/
theorem isDvdSequence_lucasU (P Q : R) : IsDvdSequence (lucasU P Q) :=
  fun _ _ h ↦ lucasU_dvd_of_dvd P Q h

/-! ### Coprimality of terms and parameters -/

/-- If {lean}`IsCoprime P Q`, then {lean}`lucasU P Q (n + 1)` is coprime to {lean}`Q` for every
{lean}`n`. -/
theorem isCoprime_lucasU_succ_left {P Q : R} (h : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q (n + 1)) Q := by
  induction n with
  | zero => simp [isCoprime_one_left]
  | succ n ih =>
    rw [lucasU_add_two, IsCoprime.sub_mul_left_left_iff]
    exact h.mul_left ih

/-- Every positive-index term $`\operatorname{lucasU}(P, Q, n + 1)` is coprime to {lean}`Q` if and
only if {lean}`IsCoprime P Q`. -/
theorem forall_isCoprime_lucasU_succ_left_iff {P Q : R} :
    (∀ n, IsCoprime (lucasU P Q (n + 1)) Q) ↔ IsCoprime P Q :=
  ⟨fun h ↦ by simpa using h 1, isCoprime_lucasU_succ_left⟩

/-- If {lean}`IsCoprime P Q`, then consecutive terms {lean}`lucasU P Q (n + 1)` and
{lean}`lucasU P Q n` are coprime for every {lean}`n`. -/
theorem isCoprime_lucasU_succ_lucasU {P Q : R} (h : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q (n + 1)) (lucasU P Q n) := by
  induction n with
  | zero => simp [isCoprime_one_left]
  | succ n ih =>
    rw [lucasU_add_two, IsCoprime.mul_sub_right_left_iff]
    exact (isCoprime_lucasU_succ_left h n).symm.mul_left ih.symm

/-- Consecutive terms of {lean}`lucasU P Q` are coprime for all $`n` if and only if
{lean}`IsCoprime P Q`. -/
theorem forall_isCoprime_lucasU_succ_lucasU_iff {P Q : R} :
    (∀ n, IsCoprime (lucasU P Q (n + 1)) (lucasU P Q n)) ↔ IsCoprime P Q := by
  refine ⟨fun h ↦ ?_, isCoprime_lucasU_succ_lucasU⟩
  have h2 := h 2
  rw [lucasU_three, lucasU_two, sq, IsCoprime.mul_sub_right_left_iff, isCoprime_comm] at h2
  exact h2

/-! ### Euclidean reduction and strong divisibility of ideal spans -/

private theorem span_pair_lucasU_add {P Q : R} (h : IsCoprime P Q) (m k : ℕ) :
    Ideal.span {lucasU P Q m, lucasU P Q (m + k)} =
      Ideal.span {lucasU P Q m, lucasU P Q k} := by
  cases m with
  | zero => simp
  | succ m =>
    have hadd : m + 1 + k = k + m + 1 := by omega
    have hsub : lucasU P Q (m + 1 + k) =
        -(Q * lucasU P Q m * lucasU P Q k - lucasU P Q (k + 1) * lucasU P Q (m + 1)) := by
      rw [hadd, lucasU_add_add_one]
      ring
    have hcop : IsCoprime (lucasU P Q (m + 1)) (Q * lucasU P Q m) :=
      (isCoprime_lucasU_succ_left h m).mul_right (isCoprime_lucasU_succ_lucasU h m)
    rw [hsub, Ideal.span_pair_neg, Ideal.span_pair_sub_mul_left,
      Ideal.span_pair_mul_left_right_of_isCoprime hcop]

private theorem span_pair_lucasU_mul_add {P Q : R} (h : IsCoprime P Q) (m q r : ℕ) :
    Ideal.span {lucasU P Q m, lucasU P Q (m * q + r)} =
      Ideal.span {lucasU P Q m, lucasU P Q r} := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    have hmr : m * (q + 1) + r = m * q + (m + r) := by ring
    rw [hmr, ih, span_pair_lucasU_add h]

/-- *Ideal-span strong divisibility for {name}`lucasU`*: in any commutative ring, if
{lean}`IsCoprime P Q`, the ideal generated by {lean}`lucasU P Q m` and {lean}`lucasU P Q n` is the
principal ideal generated by {lean}`lucasU P Q (m.gcd n)`. -/
theorem span_pair_lucasU {P Q : R} (h : IsCoprime P Q) (m n : ℕ) :
    Ideal.span {lucasU P Q m, lucasU P Q n} = Ideal.span {lucasU P Q (m.gcd n)} := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    calc
      Ideal.span {lucasU P Q m, lucasU P Q n}
        = Ideal.span {lucasU P Q m, lucasU P Q (m * (n / m) + n % m)} := by
          rw [Nat.div_add_mod]
      _ = Ideal.span {lucasU P Q (n % m), lucasU P Q m} := by
          rw [span_pair_lucasU_mul_add h, Set.pair_comm]
      _ = Ideal.span {lucasU P Q (m.gcd n)} := by
          rw [ih, ← Nat.gcd_rec]

/-- If {lean}`IsCoprime P Q` and {lean}`m.Coprime n`, then {lean}`lucasU P Q m` and
{lean}`lucasU P Q n` are coprime in {lean}`R`. -/
theorem isCoprime_lucasU_of_coprime {P Q : R} (h : IsCoprime P Q) {m n : ℕ} (hmn : m.Coprime n) :
    IsCoprime (lucasU P Q m) (lucasU P Q n) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq, ← Ideal.span_insert,
    span_pair_lucasU h, hmn.gcd_eq_one, lucasU_one, Ideal.span_singleton_one]

/-! ### Relative primality and strong divisibility in decomposition and GCD monoids -/

/-- If {lean}`IsRelPrime P Q` in a commutative ring that is a {name}`DecompositionMonoid`, then
{lean}`lucasU P Q (n + 1)` is relatively prime to {lean}`Q` for every {lean}`n`. -/
theorem isRelPrime_lucasU_succ_left [DecompositionMonoid R] {P Q : R}
    (h : IsRelPrime P Q) (n : ℕ) : IsRelPrime (lucasU P Q (n + 1)) Q := by
  induction n with
  | zero => simp [isRelPrime_one_left]
  | succ n ih =>
    rw [lucasU_add_two, IsRelPrime.sub_mul_left_left_iff]
    exact h.mul_left ih

/-- In a commutative ring that is a {name}`DecompositionMonoid`, every positive-index term
$`\operatorname{lucasU}(P, Q, n + 1)` is relatively prime to {lean}`Q` if and only if
{lean}`IsRelPrime P Q`. -/
theorem forall_isRelPrime_lucasU_succ_left_iff [DecompositionMonoid R] {P Q : R} :
    (∀ n, IsRelPrime (lucasU P Q (n + 1)) Q) ↔ IsRelPrime P Q :=
  ⟨fun h ↦ by simpa using h 1, isRelPrime_lucasU_succ_left⟩

/-- If {lean}`IsRelPrime P Q` in a commutative ring that is a {name}`DecompositionMonoid`, then
consecutive terms {lean}`lucasU P Q (n + 1)` and {lean}`lucasU P Q n` are relatively prime for every
{lean}`n`. -/
theorem isRelPrime_lucasU_succ_lucasU [DecompositionMonoid R] {P Q : R}
    (h : IsRelPrime P Q) (n : ℕ) : IsRelPrime (lucasU P Q (n + 1)) (lucasU P Q n) := by
  induction n with
  | zero => simp [isRelPrime_one_left]
  | succ n ih =>
    rw [lucasU_add_two, IsRelPrime.mul_sub_right_left_iff]
    exact (isRelPrime_lucasU_succ_left h n).symm.mul_left ih.symm

/-- In a commutative ring that is a {name}`DecompositionMonoid`, consecutive terms of
{lean}`lucasU P Q` are relatively prime for all $`n` if and only if {lean}`IsRelPrime P Q`. -/
theorem forall_isRelPrime_lucasU_succ_lucasU_iff [DecompositionMonoid R] {P Q : R} :
    (∀ n, IsRelPrime (lucasU P Q (n + 1)) (lucasU P Q n)) ↔ IsRelPrime P Q := by
  refine ⟨fun h ↦ ?_, isRelPrime_lucasU_succ_lucasU⟩
  have h2 := h 2
  rw [lucasU_three, lucasU_two, sq, IsRelPrime.mul_sub_right_left_iff, isRelPrime_comm] at h2
  exact h2

private theorem dvd_lucasU_and_dvd_lucasU_add_iff [DecompositionMonoid R] {P Q d : R}
    (h : IsRelPrime P Q) (m k : ℕ) :
    (d ∣ lucasU P Q m ∧ d ∣ lucasU P Q (m + k)) ↔ (d ∣ lucasU P Q m ∧ d ∣ lucasU P Q k) := by
  cases m with
  | zero => rw [zero_add]
  | succ m =>
    refine and_congr_right fun hdm ↦ ?_
    have hadd : m + 1 + k = k + m + 1 := by omega
    have hsub : lucasU P Q (m + 1 + k) + Q * lucasU P Q m * lucasU P Q k =
        lucasU P Q (k + 1) * lucasU P Q (m + 1) := by
      rw [hadd, lucasU_add_add_one]
      ring
    have hd : d ∣ lucasU P Q (m + 1 + k) + Q * lucasU P Q m * lucasU P Q k :=
      hsub ▸ dvd_mul_of_dvd_right hdm _
    have hrel : IsRelPrime d (Q * lucasU P Q m) :=
      ((isRelPrime_lucasU_succ_left h m).mul_right
        (isRelPrime_lucasU_succ_lucasU h m)).of_dvd_left hdm
    constructor
    · intro hdmk
      exact hrel.dvd_of_dvd_mul_left ((dvd_add_right hdmk).mp hd)
    · intro hdk
      exact (dvd_add_left (dvd_mul_of_dvd_right hdk _)).mp hd

private theorem dvd_lucasU_and_dvd_lucasU_mul_add_iff [DecompositionMonoid R] {P Q d : R}
    (h : IsRelPrime P Q) (m q r : ℕ) :
    (d ∣ lucasU P Q m ∧ d ∣ lucasU P Q (m * q + r)) ↔ (d ∣ lucasU P Q m ∧ d ∣ lucasU P Q r) := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    have hmr : m * (q + 1) + r = m * q + (m + r) := by ring
    rw [hmr, ih, dvd_lucasU_and_dvd_lucasU_add_iff h]

/-- *Common-divisor strong divisibility of {name}`lucasU` in a {name}`DecompositionMonoid`*: in any
commutative ring that is a {name}`DecompositionMonoid`, if {lean}`IsRelPrime P Q`, an element
divides {lean}`lucasU P Q (m.gcd n)` if and only if it divides both {lean}`lucasU P Q m` and
{lean}`lucasU P Q n`. -/
theorem dvd_lucasU_gcd_iff [DecompositionMonoid R] {P Q d : R} (h : IsRelPrime P Q) (m n : ℕ) :
    d ∣ lucasU P Q (m.gcd n) ↔ d ∣ lucasU P Q m ∧ d ∣ lucasU P Q n := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    calc
      d ∣ lucasU P Q (m.gcd n)
        ↔ d ∣ lucasU P Q (n % m) ∧ d ∣ lucasU P Q m := by
          rw [Nat.gcd_rec, ih]
      _ ↔ d ∣ lucasU P Q m ∧ d ∣ lucasU P Q (m * (n / m) + n % m) := by
          rw [and_comm, ← dvd_lucasU_and_dvd_lucasU_mul_add_iff h]
      _ ↔ d ∣ lucasU P Q m ∧ d ∣ lucasU P Q n := by
          rw [Nat.div_add_mod]

/-- If {lean}`IsRelPrime P Q` in a commutative ring that is a {name}`DecompositionMonoid` and
{lean}`m.Coprime n`, then {lean}`lucasU P Q m` and {lean}`lucasU P Q n` are relatively prime. -/
theorem isRelPrime_lucasU_of_coprime [DecompositionMonoid R] {P Q : R} (h : IsRelPrime P Q)
    {m n : ℕ} (hmn : m.Coprime n) : IsRelPrime (lucasU P Q m) (lucasU P Q n) := by
  intro d hdm hdn
  have hd : d ∣ lucasU P Q (m.gcd n) := (dvd_lucasU_gcd_iff h m n).mpr ⟨hdm, hdn⟩
  rwa [hmn.gcd_eq_one, lucasU_one, ← isUnit_iff_dvd_one] at hd

/-- *Strong divisibility of {name}`lucasU` in a commutative {name}`GCDMonoid`*: if
{lean}`IsRelPrime P Q`, then {lean}`GCDMonoid.gcd (lucasU P Q m) (lucasU P Q n)` is associated to
{lean}`lucasU P Q (m.gcd n)`. -/
theorem associated_gcd_lucasU [GCDMonoid R] {P Q : R} (h : IsRelPrime P Q) (m n : ℕ) :
    Associated (GCDMonoid.gcd (lucasU P Q m) (lucasU P Q n)) (lucasU P Q (m.gcd n)) :=
  associated_of_dvd_dvd
    ((dvd_lucasU_gcd_iff h m n).mpr ⟨gcd_dvd_left _ _, gcd_dvd_right _ _⟩)
    (dvd_gcd (lucasU_dvd_of_dvd P Q (Nat.gcd_dvd_left m n))
      (lucasU_dvd_of_dvd P Q (Nat.gcd_dvd_right m n)))

/-- *Strong divisibility of {name}`lucasU` in a commutative {name}`NormalizedGCDMonoid`*: if
{lean}`IsRelPrime P Q`, then $`\gcd(U_m, U_n) = \operatorname{normalize}(U_{\gcd(m, n)})`. -/
theorem gcd_lucasU_eq_normalize [NormalizedGCDMonoid R] {P Q : R} (h : IsRelPrime P Q) (m n : ℕ) :
    GCDMonoid.gcd (lucasU P Q m) (lucasU P Q n) = normalize (lucasU P Q (m.gcd n)) := by
  rw [← normalize_gcd]
  exact normalize_eq_normalize_iff_associated.mpr (associated_gcd_lucasU h m n)

end CommRing

section Int

/-- Every integer Lucas sequence of the first kind gives a natural divisibility sequence after
taking {name}`Int.natAbs`. -/
theorem isDvdSequence_natAbs_lucasU (P Q : ℤ) :
    IsDvdSequence fun n ↦ (lucasU P Q n).natAbs :=
  fun _ _ h ↦ Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_of_dvd P Q h)

/-- *Strong divisibility of integer Lucas sequences*: for coprime $`P Q : \mathbb{Z}` and all
$`m n : \mathbb{N}`,
{lean}`Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs`. -/
theorem gcd_lucasU {P Q : ℤ} (h : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.coe_gcd, gcd_lucasU_eq_normalize h.isRelPrime, ← Int.abs_eq_normalize, Int.natCast_natAbs]

/-- For coprime $`P Q : \mathbb{Z}`,
{forward_lean (ns := TauCeti)}`fun n ↦ (lucasU (P : ℤ) Q n).natAbs` is a strong divisibility
sequence on $`\mathbb{N}`. -/
theorem isStrongDvdSequence_natAbs_lucasU {P Q : ℤ} (h : IsCoprime P Q) :
    Nat.IsStrongDvdSequence fun n ↦ (lucasU P Q n).natAbs := by
  intro m n
  rw [← Int.gcd_eq_natAbs, gcd_lucasU h]

/-- *Sharp characterization of strong divisibility for integer Lucas sequences*:
{forward_lean (ns := TauCeti)}`fun n ↦ (lucasU (P : ℤ) Q n).natAbs` is a strong divisibility
sequence if and only if {lean}`IsCoprime P Q`.
-/
theorem isStrongDvdSequence_natAbs_lucasU_iff {P Q : ℤ} :
    (Nat.IsStrongDvdSequence fun n ↦ (lucasU P Q n).natAbs) ↔ IsCoprime P Q := by
  refine ⟨fun h ↦ ?_, isStrongDvdSequence_natAbs_lucasU⟩
  have h32 : Int.gcd (lucasU P Q 3) (lucasU P Q 2) = 1 := by
    simpa [Int.gcd_eq_natAbs] using h 3 2
  have hcop : IsCoprime (lucasU P Q 3) (lucasU P Q 2) := Int.isCoprime_iff_gcd_eq_one.mpr h32
  rwa [lucasU_three, lucasU_two, sq, IsCoprime.mul_sub_right_left_iff, isCoprime_comm] at hcop

/-- Degenerate root-of-unity check: at `(1, 1)` (sixth roots of unity), `lucasU 1 1 3 = 0` and
`lucasU 1 1 6 = 0`, and strong divisibility holds with `gcd(0, 0) = 0`. -/
example : Int.gcd (lucasU 1 1 3) (lucasU 1 1 6) = (lucasU (1 : ℤ) 1 (Nat.gcd 3 6)).natAbs :=
  gcd_lucasU isCoprime_one_left 3 6

/-- Coprimality is genuinely necessary: at `P = Q = 2`, `lucasU 2 2 2 = 2` and
`lucasU 2 2 3 = 2`, so `Int.gcd (lucasU 2 2 2) (lucasU 2 2 3) = 2 ≠ 1 = |lucasU 2 2 1|`. -/
example : Int.gcd (lucasU 2 2 2) (lucasU 2 2 3) ≠ (lucasU (2 : ℤ) 2 (Nat.gcd 2 3)).natAbs := by
  norm_num [lucasU_three]

end Int

end TauCeti
