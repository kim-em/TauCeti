/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Bounds

set_option doc.verso true

/-!
# The kernel multiplicity coefficient of Ding's comparison map

For $`n \ge 1` the coefficient $`c_n = 2^n - n (n + 1) / 2 - 1` is the multiplicity, per degree
$`[K : \mathbb{Q}_p]`, of the kernel of Ding's comparison map
$`t_D \colon \operatorname{Ext}^1(\pi_{\mathrm{alg}}(\varphi, h), \pi_1(\varphi, h)) \to
\operatorname{Ext}^1(D, D) / \operatorname{Ext}^1_0(D, D)` for a generic noncritical
crystabelline $`(\varphi, \Gamma)`-module $`D` of rank $`n` over a finite extension $`K` of
$`\mathbb{Q}_p`: the source has dimension $`n + (2^n - 1) [K : \mathbb{Q}_p]`, the target
$`n + n (n + 1) / 2 \cdot [K : \mathbb{Q}_p]`, and the map is surjective, so its kernel has
dimension $`c_n [K : \mathbb{Q}_p]` (Ding, Remark 3.22(1)).

The coefficient is computed here in $`\mathbb{N}` as
{forward_lean (ns := TauCeti)}`kernelMultiplicityCoeff n`. The bound
{name}`Nat.mul_succ_div_two_add_one_le_two_pow` shows that the truncated subtraction does not
truncate, so {forward_lean (ns := TauCeti)}`kernelMultiplicityCoeff n` agrees with the integer
$`2^n - n (n + 1) / 2 - 1` ({forward}`TauCeti.cast_kernelMultiplicityCoeff`) and adds up with
$`n (n + 1) / 2 + 1` to $`2^n` ({forward}`TauCeti.kernelMultiplicityCoeff_add_eq_two_pow`), the
identity that turns rank–nullity for $`t_D` into the dimension of its kernel.

The coefficient satisfies $`c_{n + 1} = 2 c_n + n (n - 1) / 2`
({forward}`TauCeti.kernelMultiplicityCoeff_succ`), takes the values $`c_1 = c_2 = 0`, $`c_3 = 1`,
$`c_4 = 5`, $`c_5 = 16`, and vanishes exactly for $`n \le 2`
({forward}`TauCeti.kernelMultiplicityCoeff_eq_zero_iff`). By Ding, Remark 3.22(1), this means that
for $`D` as above the comparison map is injective for $`1 \le n \le 2` and has a nonzero kernel
for $`n \ge 3`; the map itself is not formalised here.

## Main definitions

* {forward_lean (ns := TauCeti)}`kernelMultiplicityCoeff n`: the natural number
  $`2^n - (n (n + 1) / 2 + 1)`.

## Main results

* {forward}`TauCeti.kernelMultiplicityCoeff_add_eq_two_pow`: $`c_n + (n (n + 1) / 2 + 1) = 2^n`.
* {forward}`TauCeti.cast_kernelMultiplicityCoeff`: $`c_n = 2^n - n (n + 1) / 2 - 1` in
  $`\mathbb{Z}`.
* {forward}`TauCeti.kernelMultiplicityCoeff_succ`: $`c_{n + 1} = 2 c_n + n (n - 1) / 2`.
* {forward}`TauCeti.kernelMultiplicityCoeff_eq_zero_iff`: $`c_n = 0 \iff n \le 2`.

## References

* Yiwen Ding, _p-adic Hodge parameters in the crystabelline representations of GL\_n_,
  Publ. Math. IHÉS 142 (2025), 1–74, Remark 3.22(1),
  [DOI: 10.1007/s10240-025-00156-2](https://doi.org/10.1007/s10240-025-00156-2).
-/

public section

namespace TauCeti

/-- The kernel multiplicity coefficient $`c_n = 2^n - (n (n + 1) / 2 + 1)`, computed in
$`\mathbb{N}`. By Ding, Remark 3.22(1), for $`n \ge 1` and a generic noncritical crystabelline
$`(\varphi, \Gamma)`-module $`D` of rank {lean}`n` over a finite extension $`K` of $`\mathbb{Q}_p`,
the kernel of Ding's comparison map $`t_D` has dimension $`c_n [K : \mathbb{Q}_p]`. -/
def kernelMultiplicityCoeff (n : ℕ) : ℕ :=
  2 ^ n - (n * (n + 1) / 2 + 1)

/-- The natural subtraction defining {name}`kernelMultiplicityCoeff` does not truncate:
$`c_n + (n (n + 1) / 2 + 1) = 2^n`. -/
theorem kernelMultiplicityCoeff_add_eq_two_pow (n : ℕ) :
    kernelMultiplicityCoeff n + (n * (n + 1) / 2 + 1) = 2 ^ n :=
  Nat.sub_add_cancel (Nat.mul_succ_div_two_add_one_le_two_pow n)

/-- The kernel multiplicity coefficient as an integer: $`c_n = 2^n - n (n + 1) / 2 - 1`. -/
theorem cast_kernelMultiplicityCoeff (n : ℕ) :
    (kernelMultiplicityCoeff n : ℤ) = 2 ^ n - n * (n + 1) / 2 - 1 := by
  have h := congrArg (fun m : ℕ ↦ (m : ℤ)) (kernelMultiplicityCoeff_add_eq_two_pow n)
  push_cast at h
  omega

/-- The recursion $`c_{n + 1} = 2 c_n + n (n - 1) / 2`. -/
theorem kernelMultiplicityCoeff_succ (n : ℕ) :
    kernelMultiplicityCoeff (n + 1) =
      2 * kernelMultiplicityCoeff n + n * (n - 1) / 2 := by
  have h := kernelMultiplicityCoeff_add_eq_two_pow n
  have hsucc := kernelMultiplicityCoeff_add_eq_two_pow (n + 1)
  -- Both triangular numbers are read off `n (n - 1)`.
  have h₁ : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; ring
  have h₂ : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h₁] at h
  rw [h₂, h₁, pow_succ] at hsucc
  omega

/-- $`c_0 = 0`. -/
@[simp]
theorem kernelMultiplicityCoeff_zero : kernelMultiplicityCoeff 0 = 0 := by
  decide

/-- $`c_1 = 0`; by Ding, Remark 3.22(1), the comparison map is therefore injective in rank one. -/
@[simp]
theorem kernelMultiplicityCoeff_one : kernelMultiplicityCoeff 1 = 0 := by
  decide

/-- $`c_2 = 0`; by Ding, Remark 3.22(1), the comparison map is therefore injective in rank two. -/
@[simp]
theorem kernelMultiplicityCoeff_two : kernelMultiplicityCoeff 2 = 0 := by
  decide

/-- $`c_3 = 1`; by Ding, Remark 3.22(1), the kernel of the comparison map in rank three therefore
has dimension $`[K : \mathbb{Q}_p]`. -/
@[simp]
theorem kernelMultiplicityCoeff_three : kernelMultiplicityCoeff 3 = 1 := by
  decide

/-- $`c_4 = 5`. -/
@[simp]
theorem kernelMultiplicityCoeff_four : kernelMultiplicityCoeff 4 = 5 := by
  decide

/-- $`c_5 = 16`. -/
@[simp]
theorem kernelMultiplicityCoeff_five : kernelMultiplicityCoeff 5 = 16 := by
  decide

/-- From rank three on the kernel multiplicity coefficient is positive. -/
theorem kernelMultiplicityCoeff_pos {n : ℕ} (hn : 3 ≤ n) : 0 < kernelMultiplicityCoeff n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [kernelMultiplicityCoeff_succ]
    omega

/-- The kernel multiplicity coefficient vanishes exactly in rank at most two. -/
theorem kernelMultiplicityCoeff_eq_zero_iff {n : ℕ} : kernelMultiplicityCoeff n = 0 ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hn
    exact (kernelMultiplicityCoeff_pos (by omega)).ne' h
  · interval_cases n <;> simp

end TauCeti
