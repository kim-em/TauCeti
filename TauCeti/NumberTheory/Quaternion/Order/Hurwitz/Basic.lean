/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.NumberTheory.Quaternion.Order.Basic
public import TauCeti.RingTheory.IntegralOrder.Maximal
import TauCeti.Data.Int.SumSquares
-- `round` on `ℚ`, used only in proofs.
import Mathlib.Data.Rat.Floor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hurwitz order

The *Hurwitz order* of Hamilton's rational quaternions $`\mathbb{H}[\mathbb{Q},-1,-1]` is
$`O_H = \mathbb{Z} \omega + \mathbb{Z} i + \mathbb{Z} j + \mathbb{Z} k` with
$`\omega = (1 + i + j + k) / 2`, the quaternions whose four coordinates are either all integers or
all in $`1/2 + \mathbb{Z}`. It contains the Lipschitz order
$`\mathbb{Z}\langle i, j\rangle = \mathbb{Z} + \mathbb{Z} i + \mathbb{Z} j + \mathbb{Z} k`
($`\operatorname{standardOrder}(\mathbb{Z}, -1, 0, -1)`) with index $`2`, and it is the unique
order properly containing it: if $`\alpha = t + x i + y j + z k` lies in an order containing $`i`
and $`j`, the reduced traces of $`\alpha`, $`\alpha i`, $`\alpha j`, $`\alpha k` are the integers
$`2t, -2x, -2y, -2z`, and the reduced norm $`t^2 + x^2 + y^2 + z^2` is an integer too, which forces
$`2t, 2x, 2y, 2z` to have the same parity. Consequently the Hurwitz order is a maximal
$`\mathbb{Z}`-order, while the Lipschitz order is not.

Unlike the Lipschitz order, the Hurwitz order is norm-Euclidean: every rational quaternion lies
within reduced norm $`1/2` of $`O_H`, because the half-integral points fill the holes of the
integral lattice $`\mathbb{Z}^4`. Hence division with remainder holds in $`O_H`, the input to the
principality of its one-sided ideals and to the computation of its class number.

## Main definitions

* {forward}`TauCeti.QuaternionAlgebra.hurwitzOrder`: the Hurwitz order $`O_H` of
  $`\mathbb{H}[\mathbb{Q},-1,-1]`.

## Main results

* {forward}`TauCeti.QuaternionAlgebra.mem_hurwitzOrder_iff`: a quaternion lies in $`O_H` exactly
  when its coordinates are all integers or all in $`1/2 + \mathbb{Z}`.
* {forward}`TauCeti.QuaternionAlgebra.mem_hurwitzOrder_iff_exists_div_two`: $`O_H` consists of the
  quaternions $`\langle A/2, B/2, C/2, D/2\rangle` with $`4 \mid A^2 + B^2 + C^2 + D^2`.
* {forward}`TauCeti.QuaternionAlgebra.toSubmodule_hurwitzOrder`: $`O_H` is the $`\mathbb{Z}`-span of
  $`\omega, i, j, k`.
* {forward}`TauCeti.QuaternionAlgebra.hurwitzOrder_le_iff` and
  {forward}`TauCeti.QuaternionAlgebra.adjoin_eq_hurwitzOrder`:
  $`O_H = \mathbb{Z}\langle i, j, \omega\rangle`.
* {forward}`TauCeti.QuaternionAlgebra.isOrder_hurwitzOrder`: $`O_H` is a $`\mathbb{Z}`-order.
* {forward}`TauCeti.QuaternionAlgebra.standardOrder_lt_hurwitzOrder` and
  {forward}`TauCeti.QuaternionAlgebra.relIndex_standardOrder_hurwitzOrder`: the Lipschitz order is a
  subgroup of index $`2` of $`O_H`.
* {forward}`TauCeti.QuaternionAlgebra.le_hurwitzOrder_of_standardOrder_le`: every order containing
  the Lipschitz order lies in $`O_H`.
* {forward}`TauCeti.QuaternionAlgebra.eq_hurwitzOrder_of_standardOrder_lt`: $`O_H` is the only order
  properly containing the Lipschitz order.
* {forward}`TauCeti.QuaternionAlgebra.isMaximalOrder_hurwitzOrder`: $`O_H` is a maximal
  $`\mathbb{Z}`-order, and {forward}`TauCeti.QuaternionAlgebra.not_isMaximalOrder_standardOrder`:
  the Lipschitz order is not.
* {forward}`TauCeti.QuaternionAlgebra.exists_mem_hurwitzOrder_normForm_sub_le_half`: every
  quaternion $`\gamma` has some $`\mu \in O_H` with $`\operatorname{nrd}(\gamma - \mu) \le 1/2`.
* {forward}`TauCeti.QuaternionAlgebra.exists_mem_hurwitzOrder_eq_mul_add_normForm_lt` and
  {forward}`TauCeti.QuaternionAlgebra.exists_mem_hurwitzOrder_eq_mul_add_normForm_lt'`: $`O_H` is
  right and left norm-Euclidean.

## References

* J. Voight, _Quaternion algebras_, Graduate Texts in Mathematics 288 (2021), Section 11.1, in
  particular Lemma 11.1.2, and Section 11.3, Lemma 11.3.1 and Proposition 11.3.2.
* A. Hurwitz, _Vorlesungen über die Zahlentheorie der Quaternionen_, Springer (1919).
-/

public section

open Submodule TauCeti.IntegralOrder QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-- The *Hurwitz order* $`O_H = \mathbb{Z} \omega + \mathbb{Z} i + \mathbb{Z} j + \mathbb{Z} k` of
$`\mathbb{H}[\mathbb{Q},-1,-1]`, where $`\omega = (1 + i + j + k) / 2`: the quaternions
$`a \omega + b i + c j + d k` with $`a, b, c, d \in \mathbb{Z}`. Its elements are the quaternions
whose coordinates are all integers or all in $`1/2 + \mathbb{Z}`
({forward}`TauCeti.QuaternionAlgebra.mem_hurwitzOrder_iff`). -/
def hurwitzOrder : Subalgebra ℤ ℍ[ℚ,-1,-1] where
  carrier := {x | ∃ a b c d : ℤ, x = ⟨a / 2, a / 2 + b, a / 2 + c, a / 2 + d⟩}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    refine ⟨-a * e - a * (f + g + h) - e * (b + c + d) - 2 * (b * f + c * g + d * h),
      a * e + a * (f + h) + e * (b + c) + c * h - d * g + b * f + c * g + d * h,
      a * e + a * (f + g) + e * (c + d) - b * h + d * f + b * f + c * g + d * h,
      a * e + a * (g + h) + e * (b + d) + b * g - c * f + b * f + c * g + d * h, ?_⟩
    ext <;> simp <;> ring
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    exact ⟨a + e, b + f, c + g, d + h, by ext <;> simp <;> ring⟩
  algebraMap_mem' n := ⟨2 * n, -n, -n, -n, by ext <;> simp⟩

/-- Membership in the Hurwitz order, in the coordinates $`a \omega + b i + c j + d k` with respect
to $`\omega = (1 + i + j + k) / 2, i, j, k`. -/
theorem mem_hurwitzOrder_iff_exists {x : ℍ[ℚ,-1,-1]} :
    x ∈ hurwitzOrder ↔ ∃ a b c d : ℤ, x = ⟨a / 2, a / 2 + b, a / 2 + c, a / 2 + d⟩ :=
  Iff.rfl

/-- *The Hurwitz order in coordinates.* A quaternion lies in the Hurwitz order exactly when its
four coordinates are either all integers or all in $`1/2 + \mathbb{Z}`. -/
theorem mem_hurwitzOrder_iff {x : ℍ[ℚ,-1,-1]} :
    x ∈ hurwitzOrder ↔ (∃ a b c d : ℤ, x = ⟨a, b, c, d⟩) ∨
      ∃ a b c d : ℤ, x = ⟨a + 1 / 2, b + 1 / 2, c + 1 / 2, d + 1 / 2⟩ := by
  rw [mem_hurwitzOrder_iff_exists]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' a
    · exact .inl ⟨m, m + b, m + c, m + d, by ext <;> push_cast <;> ring⟩
    · exact .inr ⟨m, m + b, m + c, m + d, by ext <;> push_cast <;> ring⟩
  · rintro (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · exact ⟨2 * a, b - a, c - a, d - a, by ext <;> push_cast <;> ring⟩
    · exact ⟨2 * a + 1, b - a, c - a, d - a, by ext <;> push_cast <;> ring⟩

/-- *The Hurwitz order in doubled coordinates.* A quaternion lies in the Hurwitz order exactly when
it is $`\langle A/2, B/2, C/2, D/2\rangle` for integers $`A, B, C, D` with $`A^2 + B^2 + C^2 + D^2`
divisible by $`4`, that is, with $`A, B, C, D` of the same parity. -/
theorem mem_hurwitzOrder_iff_exists_div_two {x : ℍ[ℚ,-1,-1]} :
    x ∈ hurwitzOrder ↔ ∃ A B C D : ℤ, 4 ∣ A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 ∧
      x = ⟨A / 2, B / 2, C / 2, D / 2⟩ := by
  rw [mem_hurwitzOrder_iff_exists]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨a, a + 2 * b, a + 2 * c, a + 2 * d,
      ⟨a ^ 2 + a * (b + c + d) + b ^ 2 + c ^ 2 + d ^ 2, by ring⟩, by ext <;> push_cast <;> ring⟩
  · rintro ⟨A, B, C, D, h, rfl⟩
    obtain ⟨b, c, d, rfl, rfl, rfl⟩ := exists_eq_add_two_mul_of_four_dvd_sq_add_sq_add_sq_add_sq h
    exact ⟨A, b, c, d, by ext <;> push_cast <;> ring⟩

/-- The Hurwitz quaternion $`\omega = (1 + i + j + k) / 2` lies in the Hurwitz order. -/
theorem omega_mem_hurwitzOrder : (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ[ℚ,-1,-1]) ∈ hurwitzOrder :=
  ⟨1, 0, 0, 0, by ext <;> simp⟩

/-- The quaternion $`i` lies in the Hurwitz order. -/
theorem i_mem_hurwitzOrder : (⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]) ∈ hurwitzOrder :=
  ⟨0, 1, 0, 0, by ext <;> simp⟩

/-- The quaternion $`j` lies in the Hurwitz order. -/
theorem j_mem_hurwitzOrder : (⟨0, 0, 1, 0⟩ : ℍ[ℚ,-1,-1]) ∈ hurwitzOrder :=
  ⟨0, 0, 1, 0, by ext <;> simp⟩

/-- The Hurwitz order $`O_H` is the $`\mathbb{Z}`-span of $`\omega = (1 + i + j + k) / 2, i, j, k`.
-/
theorem toSubmodule_hurwitzOrder :
    Subalgebra.toSubmodule hurwitzOrder = span ℤ (Set.range ![(⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ :
      ℍ[ℚ,-1,-1]), ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_hurwitzOrder_iff_exists, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨![a, b, c, d], by ext <;> simp [Fin.sum_univ_four] <;> ring⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, v 2, v 3, by ext <;> simp [Fin.sum_univ_four] <;> ring⟩

/-- The Hurwitz order lies in a $`\mathbb{Z}`-subalgebra {lean}`Λ` of
$`\mathbb{H}[\mathbb{Q},-1,-1]` exactly when $`i`, $`j` and $`\omega = (1 + i + j + k) / 2` do. -/
theorem hurwitzOrder_le_iff {Λ : Subalgebra ℤ ℍ[ℚ,-1,-1]} :
    hurwitzOrder ≤ Λ ↔
      ⟨0, 1, 0, 0⟩ ∈ Λ ∧ ⟨0, 0, 1, 0⟩ ∈ Λ ∧ ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∈ Λ := by
  refine ⟨fun h => ⟨h i_mem_hurwitzOrder, h j_mem_hurwitzOrder, h omega_mem_hurwitzOrder⟩, ?_⟩
  rintro ⟨hi, hj, hω⟩ x hx
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_hurwitzOrder] at hx
  -- `k = i * j`, so all four spanning vectors lie in `Λ`
  have hk : (⟨0, 0, 0, 1⟩ : ℍ[ℚ,-1,-1]) ∈ Λ := by
    convert Λ.mul_mem hi hj using 1
    ext <;> simp
  refine (span_le (p := Subalgebra.toSubmodule Λ)).2 (Set.range_subset_iff.2 fun n => ?_) hx
  fin_cases n
  exacts [hω, hi, hj, hk]

/-- The Hurwitz order is the $`\mathbb{Z}`-subalgebra $`\mathbb{Z}\langle i, j, \omega\rangle`
generated by $`i`, $`j` and $`\omega = (1 + i + j + k) / 2`. -/
theorem adjoin_eq_hurwitzOrder :
    Algebra.adjoin ℤ {(⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]), ⟨0, 0, 1, 0⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩} =
      hurwitzOrder := by
  refine le_antisymm ?_ (hurwitzOrder_le_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨i_mem_hurwitzOrder, j_mem_hurwitzOrder, omega_mem_hurwitzOrder⟩
  all_goals exact Algebra.subset_adjoin (by simp)

/-- The *Lipschitz order* $`\mathbb{Z}\langle i, j\rangle` lies in the Hurwitz order. -/
theorem standardOrder_le_hurwitzOrder :
    standardOrder ℤ (-1 : ℚ) 0 (-1) ≤ hurwitzOrder :=
  standardOrder_le_iff.2 ⟨i_mem_hurwitzOrder, j_mem_hurwitzOrder⟩

/-- The Lipschitz order $`\mathbb{Z}\langle i, j\rangle` is properly contained in the Hurwitz order.
-/
theorem standardOrder_lt_hurwitzOrder :
    standardOrder ℤ (-1 : ℚ) 0 (-1) < hurwitzOrder :=
  lt_iff_le_and_exists_mem_notMem.2
    ⟨standardOrder_le_hurwitzOrder, _, omega_mem_hurwitzOrder, omega_notMem_standardOrder⟩

/-- *The Lipschitz order has index $`2` in the Hurwitz order*: every Hurwitz quaternion lies in
$`\mathbb{Z}\langle i, j\rangle` or differs from an element of it by
$`\omega = (1 + i + j + k) / 2`. -/
theorem relIndex_standardOrder_hurwitzOrder :
    (Subalgebra.toSubmodule (standardOrder ℤ (-1 : ℚ) 0 (-1))).toAddSubgroup.relIndex
      (Subalgebra.toSubmodule hurwitzOrder).toAddSubgroup = 2 := by
  refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.2
    ⟨_, omega_mem_hurwitzOrder, omega_notMem_standardOrder, fun x hx => ?_⟩
  simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule,
    mem_standardOrder_int_iff] at hx ⊢
  rcases mem_hurwitzOrder_iff.1 hx with ⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · exact .inr ⟨a, b, c, d, rfl⟩
  · exact .inl ⟨a + 1, b + 1, c + 1, d + 1, by ext <;> simp <;> ring⟩

/-- *The Hurwitz order is a $`\mathbb{Z}`-order* in $`\mathbb{H}[\mathbb{Q},-1,-1]`. -/
theorem isOrder_hurwitzOrder : IsOrder ℚ hurwitzOrder := by
  have : Module.Finite ℤ hurwitzOrder :=
    Module.Finite.iff_fg.2 (toSubmodule_hurwitzOrder ▸ fg_span (Set.finite_range _))
  exact (isOrder_standardOrder ⟨-1, by simp⟩ ⟨0, by simp⟩ ⟨-1, by simp⟩).of_le
    standardOrder_le_hurwitzOrder

/-- *Every order containing the Lipschitz order lies in the Hurwitz order.* If $`\alpha` lies in a
$`\mathbb{Z}`-order {lean}`Λ` containing $`\mathbb{Z}\langle i, j\rangle`, the reduced traces of
$`\alpha`, $`\alpha i`, $`\alpha j` and $`\alpha k` show that the coordinates of $`2 \alpha` are
integers, and the integrality of the reduced norm of $`\alpha` forces them to have the same parity.
-/
theorem le_hurwitzOrder_of_standardOrder_le {Λ : Subalgebra ℤ ℍ[ℚ,-1,-1]} (hΛ : IsOrder ℚ Λ)
    (hle : standardOrder ℤ (-1 : ℚ) 0 (-1) ≤ Λ) : Λ ≤ hurwitzOrder := by
  intro x hx
  have hi := hle i_mem_standardOrder
  have hj := hle j_mem_standardOrder
  -- the reduced traces of `x`, `x i`, `x j`, `x k` are `2 t, -2 x₁, -2 x₂, -2 x₃`
  obtain ⟨A, hA⟩ := hΛ.two_mul_re_add_mul_imI_mem_range hx
  obtain ⟨B, hB⟩ := hΛ.two_mul_re_add_mul_imI_mem_range (Λ.mul_mem hx hi)
  obtain ⟨C, hC⟩ := hΛ.two_mul_re_add_mul_imI_mem_range (Λ.mul_mem hx hj)
  obtain ⟨D, hD⟩ := hΛ.two_mul_re_add_mul_imI_mem_range (Λ.mul_mem hx (Λ.mul_mem hi hj))
  obtain ⟨n, hn⟩ := hΛ.normForm_mem_range hx
  simp only [eq_intCast] at hA hB hC hD hn
  simp only [QuaternionAlgebra.re_mul, zero_mul, add_zero, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hA hB hC hD
  rw [normForm_apply_coordinates] at hn
  have hsum : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 4 * n := by
    have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 + (C : ℚ) ^ 2 + (D : ℚ) ^ 2 = 4 * n := by
      rw [hA, hB, hC, hD, hn]
      ring
    exact_mod_cast this
  obtain ⟨b, c, d, rfl, rfl, rfl⟩ :=
    exists_eq_add_two_mul_of_four_dvd_sq_add_sq_add_sq_add_sq ⟨n, hsum⟩
  refine ⟨A, -b - A, -c - A, -d - A, ?_⟩
  ext <;> push_cast at hB hC hD ⊢ <;> linarith

/-- *The Hurwitz order is the unique order properly containing the Lipschitz order.* -/
theorem eq_hurwitzOrder_of_standardOrder_lt {Λ : Subalgebra ℤ ℍ[ℚ,-1,-1]} (hΛ : IsOrder ℚ Λ)
    (hlt : standardOrder ℤ (-1 : ℚ) 0 (-1) < Λ) : Λ = hurwitzOrder := by
  refine le_antisymm (le_hurwitzOrder_of_standardOrder_le hΛ hlt.le) ?_
  obtain ⟨x, hxΛ, hxL⟩ := exists_mem_notMem_of_lt hlt
  -- `x` has half-integral coordinates, so `ω` differs from `x` by a Lipschitz quaternion
  rcases mem_hurwitzOrder_iff.1 (le_hurwitzOrder_of_standardOrder_le hΛ hlt.le hxΛ) with
    ⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · exact absurd (mem_standardOrder_int_iff.2 ⟨a, b, c, d, rfl⟩) hxL
  have hy := hlt.le (mem_standardOrder_int_iff.2 ⟨a, b, c, d, rfl⟩)
  have hω : (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ[ℚ,-1,-1]) ∈ Λ := by
    convert Λ.sub_mem hxΛ hy using 1
    ext <;> simp
  exact hurwitzOrder_le_iff.2 ⟨hlt.le i_mem_standardOrder, hlt.le j_mem_standardOrder, hω⟩

/-- *The Hurwitz order is a maximal order.* Every order containing $`O_H` properly contains the
Lipschitz order, so it is $`O_H`. -/
theorem isMaximalOrder_hurwitzOrder : IsMaximalOrder ℚ hurwitzOrder :=
  ⟨isOrder_hurwitzOrder, fun _ hΛ hle =>
    (eq_hurwitzOrder_of_standardOrder_lt hΛ (standardOrder_lt_hurwitzOrder.trans_le hle)).le⟩

/-- *The Lipschitz order is not maximal*: it is properly contained in the Hurwitz order. -/
theorem not_isMaximalOrder_standardOrder :
    ¬IsMaximalOrder ℚ (standardOrder ℤ (-1 : ℚ) 0 (-1)) := fun h =>
  standardOrder_lt_hurwitzOrder.not_ge (h.2 isOrder_hurwitzOrder standardOrder_lt_hurwitzOrder.le)

/-! ### The Euclidean property -/

/-- For a rational {lean}`t` with $`|t| \le 1/2`, the half-integer $`e + 1/2 = \pm 1/2` of the sign
of {lean}`t` satisfies $`t^2 + (t - (e + 1/2))^2 \le 1/4`. -/
private theorem exists_sq_add_sq_sub_le {t : ℚ} (ht : |t| ≤ 1 / 2) :
    ∃ e : ℤ, t ^ 2 + (t - (e + 1 / 2)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  by_cases h : 0 ≤ t
  · exact ⟨0, by push_cast; nlinarith⟩
  · exact ⟨-1, by push_cast; nlinarith⟩

/-- *Every quaternion lies within reduced norm $`1/2` of the Hurwitz order.* Rounding the
coordinates of {lean}`γ` gives a Lipschitz quaternion $`n` with $`\gamma - n` in the cube
$`[-1/2, 1/2]^4`, and the reduced norms of $`\gamma - n` and of $`\gamma - n - h`, for the
half-integral $`h = (\pm 1 \pm i \pm j \pm k) / 2` whose signs match those of the coordinates of
$`\gamma - n`, add up to at most $`1`. -/
theorem exists_mem_hurwitzOrder_normForm_sub_le_half (γ : ℍ[ℚ,-1,-1]) :
    ∃ μ ∈ hurwitzOrder, normForm (-1 : ℚ) 0 (-1) (γ - μ) ≤ 1 / 2 := by
  set n : ℍ[ℚ,-1,-1] := ⟨round γ.re, round γ.imI, round γ.imJ, round γ.imK⟩
  have hn : n ∈ hurwitzOrder := mem_hurwitzOrder_iff.2 (.inl ⟨_, _, _, _, rfl⟩)
  obtain ⟨e₀, h₀⟩ := exists_sq_add_sq_sub_le (abs_sub_round γ.re)
  obtain ⟨e₁, h₁⟩ := exists_sq_add_sq_sub_le (abs_sub_round γ.imI)
  obtain ⟨e₂, h₂⟩ := exists_sq_add_sq_sub_le (abs_sub_round γ.imJ)
  obtain ⟨e₃, h₃⟩ := exists_sq_add_sq_sub_le (abs_sub_round γ.imK)
  have hh : n + ⟨e₀ + 1 / 2, e₁ + 1 / 2, e₂ + 1 / 2, e₃ + 1 / 2⟩ ∈ hurwitzOrder :=
    add_mem hn (mem_hurwitzOrder_iff.2 (.inr ⟨_, _, _, _, rfl⟩))
  by_contra! hlt
  have hn' := hlt n hn
  have hh' := hlt _ hh
  simp only [normForm_apply_coordinates, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
    QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_add,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, n] at hn' hh'
  linarith

/-- *The Hurwitz order is right norm-Euclidean.* For $`\alpha, \beta \in O_H` with $`\beta \ne 0`
there are $`\mu, \rho \in O_H` with $`\alpha = \beta \mu + \rho` and
$`\operatorname{nrd}(\rho) < \operatorname{nrd}(\beta)`. -/
theorem exists_mem_hurwitzOrder_eq_mul_add_normForm_lt {α β : ℍ[ℚ,-1,-1]}
    (hα : α ∈ hurwitzOrder) (hβ : β ∈ hurwitzOrder) (hβ₀ : β ≠ 0) :
    ∃ μ ∈ hurwitzOrder, ∃ ρ ∈ hurwitzOrder, α = β * μ + ρ ∧
      normForm (-1 : ℚ) 0 (-1) ρ < normForm (-1 : ℚ) 0 (-1) β := by
  have hpos : 0 < normForm (-1 : ℚ) 0 (-1) β :=
    posDef_normForm_of_neg (by norm_num) (by norm_num) β hβ₀
  set γ := β⁻¹ * α
  have hγ : β * γ = α := mul_inv_cancel_left₀ hβ₀ α
  obtain ⟨μ, hμ, hle⟩ := exists_mem_hurwitzOrder_normForm_sub_le_half γ
  refine ⟨μ, hμ, α - β * μ, sub_mem hα (mul_mem hβ hμ), (add_sub_cancel _ _).symm, ?_⟩
  rw [← hγ, ← mul_sub, normForm_mul]
  nlinarith

/-- *The Hurwitz order is left norm-Euclidean.* For $`\alpha, \beta \in O_H` with $`\beta \ne 0`
there are $`\mu, \rho \in O_H` with $`\alpha = \mu \beta + \rho` and
$`\operatorname{nrd}(\rho) < \operatorname{nrd}(\beta)`. -/
theorem exists_mem_hurwitzOrder_eq_mul_add_normForm_lt' {α β : ℍ[ℚ,-1,-1]}
    (hα : α ∈ hurwitzOrder) (hβ : β ∈ hurwitzOrder) (hβ₀ : β ≠ 0) :
    ∃ μ ∈ hurwitzOrder, ∃ ρ ∈ hurwitzOrder, α = μ * β + ρ ∧
      normForm (-1 : ℚ) 0 (-1) ρ < normForm (-1 : ℚ) 0 (-1) β := by
  have hpos : 0 < normForm (-1 : ℚ) 0 (-1) β :=
    posDef_normForm_of_neg (by norm_num) (by norm_num) β hβ₀
  set γ := α * β⁻¹
  have hγ : γ * β = α := inv_mul_cancel_right₀ hβ₀ α
  obtain ⟨μ, hμ, hle⟩ := exists_mem_hurwitzOrder_normForm_sub_le_half γ
  refine ⟨μ, hμ, α - μ * β, sub_mem hα (mul_mem hμ hβ), (add_sub_cancel _ _).symm, ?_⟩
  rw [← hγ, ← sub_mul, normForm_mul]
  nlinarith

end TauCeti.QuaternionAlgebra
