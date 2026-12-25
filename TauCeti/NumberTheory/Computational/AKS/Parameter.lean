/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The AKS modulus

The second step of the AKS primality test, as presented by Shoup, chooses the least modulus
$`r \ge 2` such that either $`n` and $`r` have a common factor greater than one, or they are coprime
and the multiplicative order of $`n` modulo $`r` exceeds $`4 \operatorname{len}(n)^2`, where
$`\operatorname{len}(n)` is the binary length of $`n`. For $`n > 1` the candidate $`r = n` has the
common factor $`n`, so the least such modulus exists and lies between $`2` and $`n`. Inputs
$`n \le 1` get the value zero.

## Main definitions

* {forward_lean}`TauCeti.Computational.aksOrder n r`: the multiplicative order of $`n` modulo $`r`.
* {forward_lean}`TauCeti.Computational.aksLen n`: the binary length {forward_lean}`Nat.log 2 n + 1`
  of $`n`, equal to {forward_lean}`Nat.size n` for $`n \ne 0`
  ({forward}`TauCeti.Computational.aksLen_eq_size`).
* {forward_lean}`TauCeti.Computational.AKSAdmissible n r`: the common-factor or order condition on
  $`r`.
* {forward_lean}`TauCeti.Computational.aksParameter n`: the least $`r \ge 2` that is admissible for
  $`n`, or zero when $`n \le 1`.

## Main results

* {forward}`TauCeti.Computational.aksParameter_eq_iff`: for $`n > 1`,
  {forward_lean (ns := TauCeti.Computational.AKSAdmissible)}`aksParameter n = r` exactly when
  $`r \ge 2` is admissible and no $`s` with $`2 \le s < r` is.
* {forward}`TauCeti.Computational.two_le_aksParameter`,
  {forward}`TauCeti.Computational.aksParameter_le_self` and
  {forward}`TauCeti.Computational.aksAdmissible_aksParameter`: for $`n > 1` the parameter lies
  between $`2` and $`n` and is admissible.
* {forward}`TauCeti.Computational.aksParameter_le_of_aksAdmissible` and
  {forward}`TauCeti.Computational.not_aksAdmissible_of_lt_aksParameter`: no smaller $`r \ge 2` is
  admissible.
* {forward}`TauCeti.Computational.aksParameter_of_le_one`: the parameter is zero for $`n \le 1`.
* {forward}`TauCeti.Computational.aksOrder_def`, {forward}`TauCeti.Computational.aksLen_def` and
  {forward}`TauCeti.Computational.aksAdmissible_iff` restate the definitions.

The file ends with computed checks:
{forward_lean (ns := TauCeti.Computational.AKSAdmissible)}`aksParameter 2 = 2`;
{forward_lean (ns := TauCeti.Computational.AKSAdmissible)}`aksParameter 9 = 3`, where $`r = 2` is
inadmissible because $`9` has order one modulo $`2`; and
{forward_lean (ns := TauCeti.Computational.AKSAdmissible)}`aksParameter 1 = 0`.

## References

* V. Shoup, _A Computational Introduction to Number Theory and Algebra_, 2nd ed., §21.2,
  Figure 21.1, p. 550.
-/

public section

noncomputable section

namespace TauCeti.Computational

/-- The multiplicative order of the residue class of {lean}`n` modulo {lean}`r`; it is zero when
that class is not a unit. -/
def aksOrder (n r : ℕ) : ℕ := orderOf (n : ZMod r)

/-- {lean}`aksOrder n r` is the order of {lean}`n` in {lean}`ZMod r`. -/
theorem aksOrder_def (n r : ℕ) : aksOrder n r = orderOf (n : ZMod r) := (rfl)

/-- The binary length {lean}`Nat.log 2 n + 1` of {lean}`n`. For $`n \ne 0` it is the number of
binary digits {lean}`Nat.size n` ({forward}`aksLen_eq_size`); at $`n = 0` it is one. -/
def aksLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- {lean}`aksLen n` is {lean}`Nat.log 2 n + 1`. -/
theorem aksLen_def (n : ℕ) : aksLen n = Nat.log 2 n + 1 := (rfl)

/-- For $`n \ne 0`, {lean}`aksLen n` is the number {lean}`Nat.size n` of binary digits of {lean}`n`.
-/
theorem aksLen_eq_size {n : ℕ} (hn : n ≠ 0) : aksLen n = n.size :=
  le_antisymm (Nat.lt_size.2 (Nat.pow_log_le_self 2 hn))
    (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two n))

/-- {lean}`r` is _AKS-admissible_ for {lean}`n` when {lean}`n` and {lean}`r` have a common factor
greater than one, or when they are coprime and the multiplicative order of {lean}`n` modulo
{lean}`r` exceeds {lean}`4 * aksLen n ^ 2`. -/
def AKSAdmissible (n r : ℕ) : Prop :=
  1 < Nat.gcd n r ∨ (Nat.Coprime n r ∧ 4 * aksLen n ^ 2 < aksOrder n r)

/-- AKS-admissibility unfolded: a common factor greater than one, or coprimality together with
the order condition. -/
theorem aksAdmissible_iff {n r : ℕ} :
    AKSAdmissible n r ↔ 1 < Nat.gcd n r ∨ (Nat.Coprime n r ∧ 4 * aksLen n ^ 2 < aksOrder n r) :=
  Iff.rfl

instance (n : ℕ) : DecidablePred (AKSAdmissible n) := fun r ↦
  inferInstanceAs (Decidable (1 < Nat.gcd n r ∨
    (Nat.Coprime n r ∧ 4 * aksLen n ^ 2 < aksOrder n r)))

/-- A modulus sharing a factor greater than one with {lean}`n` is AKS-admissible for {lean}`n`. -/
theorem AKSAdmissible.of_one_lt_gcd {n r : ℕ} (h : 1 < Nat.gcd n r) : AKSAdmissible n r :=
  Or.inl h

/-- For a modulus coprime to {lean}`n`, AKS-admissibility is the order condition. -/
theorem aksAdmissible_iff_of_coprime {n r : ℕ} (h : Nat.Coprime n r) :
    AKSAdmissible n r ↔ 4 * aksLen n ^ 2 < aksOrder n r := by
  simp only [AKSAdmissible, h.gcd_eq_one, lt_irrefl, false_or, and_iff_right h]

/-- Every $`n > 1` is AKS-admissible for itself. -/
theorem aksAdmissible_self {n : ℕ} (hn : 1 < n) : AKSAdmissible n n :=
  .of_one_lt_gcd (by rwa [Nat.gcd_self])

/-- The least $`r \ge 2` that is AKS-admissible for {lean}`n`, or zero when $`n \le 1`. -/
def aksParameter (n : ℕ) : ℕ :=
  if hn : n ≤ 1 then 0 else
    -- The anonymous constructor below needs the predicate for `Nat.find` as its expected type.
    Nat.find (show ∃ r, 2 ≤ r ∧ AKSAdmissible n r from
      ⟨n, by omega, aksAdmissible_self (by omega)⟩)

/-- The parameter is zero for $`n \le 1`. -/
@[simp]
theorem aksParameter_of_le_one {n : ℕ} (hn : n ≤ 1) : aksParameter n = 0 :=
  dite_eq_left hn

/-- For $`n > 1`, {lean}`aksParameter n = r` exactly when $`r \ge 2` is AKS-admissible for {lean}`n`
and no $`s` with $`2 \le s < r` is. -/
theorem aksParameter_eq_iff {n r : ℕ} (hn : 1 < n) :
    aksParameter n = r ↔
      2 ≤ r ∧ AKSAdmissible n r ∧ ∀ s, 2 ≤ s → s < r → ¬ AKSAdmissible n s := by
  rw [aksParameter, dite_eq_right (by omega), Nat.find_eq_iff]
  exact ⟨fun ⟨h, hmin⟩ ↦ ⟨h.1, h.2, fun s hs hsr ha ↦ hmin s hsr ⟨hs, ha⟩⟩,
    fun ⟨h2, ha, hmin⟩ ↦ ⟨⟨h2, ha⟩, fun s hsr hs ↦ hmin s hs.1 hsr hs.2⟩⟩

/-- For $`n > 1` the parameter is at least two. -/
theorem two_le_aksParameter {n : ℕ} (hn : 1 < n) : 2 ≤ aksParameter n :=
  ((aksParameter_eq_iff hn).1 rfl).1

/-- For $`n > 1` the parameter is AKS-admissible for {lean}`n`. -/
theorem aksAdmissible_aksParameter {n : ℕ} (hn : 1 < n) : AKSAdmissible n (aksParameter n) :=
  ((aksParameter_eq_iff hn).1 rfl).2.1

/-- The parameter is at most every AKS-admissible $`r \ge 2`. -/
theorem aksParameter_le_of_aksAdmissible {n r : ℕ} (hr : 2 ≤ r) (h : AKSAdmissible n r) :
    aksParameter n ≤ r := by
  rcases le_or_gt n 1 with hn | hn
  · simp [aksParameter_of_le_one hn]
  · by_contra! hlt
    exact ((aksParameter_eq_iff hn).1 rfl).2.2 r hr hlt h

/-- No $`r \ge 2` below the parameter is AKS-admissible. -/
theorem not_aksAdmissible_of_lt_aksParameter {n r : ℕ} (hr : 2 ≤ r) (hlt : r < aksParameter n) :
    ¬ AKSAdmissible n r :=
  fun h ↦ (aksParameter_le_of_aksAdmissible hr h).not_gt hlt

/-- The parameter is at most {lean}`n`. -/
theorem aksParameter_le_self (n : ℕ) : aksParameter n ≤ n := by
  rcases le_or_gt n 1 with hn | hn
  · simp [aksParameter_of_le_one hn]
  · exact aksParameter_le_of_aksAdmissible hn (aksAdmissible_self hn)

example : aksParameter 2 = 2 :=
  le_antisymm (aksParameter_le_self 2) (two_le_aksParameter (by norm_num))

example : aksOrder 9 2 = 1 ∧ ¬ AKSAdmissible 9 2 ∧ aksParameter 9 = 3 := by
  have h2 : aksOrder 9 2 = 1 := orderOf_eq_one_iff.2 (by reduce_mod_char)
  have hn2 : ¬ AKSAdmissible 9 2 := by
    rw [aksAdmissible_iff_of_coprime (by norm_num), h2]
    simp [aksLen]
  refine ⟨h2, hn2, (aksParameter_eq_iff (by norm_num)).2
    ⟨by norm_num, .of_one_lt_gcd (by norm_num), fun s hs hs3 ↦ ?_⟩⟩
  obtain rfl : s = 2 := by omega
  exact hn2

example : aksParameter 1 = 0 := aksParameter_of_le_one le_rfl

end TauCeti.Computational

end
