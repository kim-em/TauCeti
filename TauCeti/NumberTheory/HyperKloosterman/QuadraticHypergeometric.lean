/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.HyperKloosterman.Basic
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic hypergeometric sums

Let $`F` be a finite field with quadratic character $`\rho`, and
$`\psi : \operatorname{AddChar}(F, K)` an additive character. The hypergeometric sum with $`N`
trivial upper parameters and the quadratic character as its one lower parameter is

  $`H_N(\psi, b) = \sum_{x_1 \cdots x_N = b y} \psi (x_1 + \cdots + x_N - y) \rho(y)`,

the sum running over the $`N`-tuples of units $`x` of $`F`, with $`y = (x_1 \cdots x_N) / b`
eliminated. It is total in $`b`: at $`b = 0` the character $`\rho` is evaluated at $`0`, and the sum
vanishes. For a unit $`b`, grouping the tuples by $`y` writes it as a twist of hyper-Kloosterman
sums,

  $`H_N(\psi, b) = \sum_{y \in F^x} \rho(y) \psi (-y) \operatorname{Kl}_N(\psi, b y)`,

and consequently $`H_{j+k}` is the multiplicative convolution of $`H_j` with the hyper-Kloosterman
sums of rank $`k`. In odd characteristic the sums $`H_{2n+1}(\psi, 4a)` are the Gauss-sum multiples
of the even orthogonal sums $`U_n(\psi, a) - \#F`
({module -checked}`TauCeti.NumberTheory.HyperKloosterman.OddChar`); they are the trace functions of
Katz's hypergeometric sheaves with these parameters.

## Main definitions

* {forward_lean}`TauCeti.quadraticHypergeometricSum F N ψ b`: the sum $`H_N(\psi, b)`.

## Main statements

* {forward}`TauCeti.quadraticHypergeometricSum_zero_right`: $`H_N(\psi, 0) = 0`.
* {forward}`TauCeti.quadraticHypergeometricSum_zero`: $`H_0(\psi, b) = \psi (-b^{-1}) \rho(b^{-1})`.
* {forward}`TauCeti.quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman`: for a unit $`b`,
  $`H_N(\psi, b) = \sum_{y \in F^x} \rho(y) \psi (-y) \operatorname{Kl}_N(\psi, b y)`.
* {forward}`TauCeti.quadraticHypergeometricSum_add`: the convolution
  $`H_{j+k}(\psi, b) = \sum_{u \in F^x} H_j(\psi, u) \operatorname{Kl}_k(\psi, u^{-1} b)`.
* {forward}`TauCeti.quadraticHypergeometricSum_one_addChar_succ`: in odd characteristic, for the
  trivial additive character, $`H_{N+1}(1, b) = 0`.

## References

* N. M. Katz, _Exponential Sums and Differential Equations_, Annals of Mathematics Studies 124,
  Princeton University Press, 1990, Chapter 8.
* D. Xu and X. Zhu, _Bessel F-isocrystals for reductive groups_, Invent. Math. 227 (2022),
  997–1092, §1.2.9.
-/

public section

open Finset

namespace TauCeti

variable (F : Type*) [Field F] [Finite F] {K : Type*} [CommRing K]

/-- The hypergeometric sum
$`H_N(\psi, b) = \sum_{x_1 \cdots x_N = b y} \psi (x_1 + \cdots + x_N - y) \rho(y)` with {lean}`N`
trivial upper parameters and the quadratic character $`\rho` of {lean}`F` as lower parameter, read
in {lean}`K` through $`\mathbb{Z} \to K`. The sum runs over the {lean}`N`-tuples of units $`x`, with
$`y = (x_1 \cdots x_N) b^{-1}`; at $`b = 0` every term has the factor $`\rho(0) = 0`. -/
noncomputable def quadraticHypergeometricSum (N : ℕ) (ψ : AddChar F K) (b : F) : K := by
  classical
  letI := Fintype.ofFinite F
  exact ∑ x : Fin N → Fˣ, ψ (∑ i, (x i : F) - (∏ i, (x i : F)) * b⁻¹) *
    quadraticChar F ((∏ i, (x i : F)) * b⁻¹)

variable {F}

/-- The defining sum of {name}`quadraticHypergeometricSum`, for any choice of the {name}`Fintype`
and decidability instances. -/
theorem quadraticHypergeometricSum_def [Fintype F] [DecidableEq F] (N : ℕ) (ψ : AddChar F K)
    (b : F) :
    quadraticHypergeometricSum F N ψ b = ∑ x : Fin N → Fˣ,
      ψ (∑ i, (x i : F) - (∏ i, (x i : F)) * b⁻¹) * quadraticChar F ((∏ i, (x i : F)) * b⁻¹) := by
  unfold quadraticHypergeometricSum
  congr!

/-- At $`b = 0` every term of the quadratic hypergeometric sum has the factor $`\rho(0) = 0`. -/
@[simp]
theorem quadraticHypergeometricSum_zero_right (N : ℕ) (ψ : AddChar F K) :
    quadraticHypergeometricSum F N ψ 0 = 0 := by
  classical
  have := Fintype.ofFinite F
  simp [quadraticHypergeometricSum_def]

/-- With no upper parameters the only tuple is the empty one, and $`y = b^{-1}`. -/
@[simp]
theorem quadraticHypergeometricSum_zero [Fintype F] [DecidableEq F] (ψ : AddChar F K) (b : F) :
    quadraticHypergeometricSum F 0 ψ b = ψ (-b⁻¹) * quadraticChar F b⁻¹ := by
  simp [quadraticHypergeometricSum_def]

/-- *The quadratic hypergeometric sum as a twist of hyper-Kloosterman sums.* For a unit {lean}`b`,
$`H_N(\psi, b) = \sum_{y \in F^x} \rho(y) \psi (-y) \operatorname{Kl}_N(\psi, b y)`: the tuples $`x`
with $`x_1 \cdots x_N = b y` are those counted by $`\operatorname{Kl}_N(\psi, b y)`. -/
theorem quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman [Fintype F] [DecidableEq F]
    (N : ℕ) (ψ : AddChar F K) (b : Fˣ) :
    quadraticHypergeometricSum F N ψ b =
      ∑ y : Fˣ, quadraticChar F y * ψ (-y) * hyperKloosterman F N ψ (b * y) := by
  -- index by `r = b y`, the product of the tuple
  rw [← Fintype.sum_equiv (Equiv.mulLeft b⁻¹)
    (fun r : Fˣ ↦ (quadraticChar F (r * b⁻¹ : F) * ψ (-(r * b⁻¹ : F)) : K) *
      hyperKloosterman F N ψ r)
    (fun y : Fˣ ↦ (quadraticChar F y * ψ (-y) : K) * hyperKloosterman F N ψ (b * y))
    fun r ↦ by simp [mul_comm (r : F)],
    sum_mul_hyperKloosterman, quadraticHypergeometricSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Units.coe_prod, Units.val_inv_eq_inv_val, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- *Multiplicative convolution.* The quadratic hypergeometric sum with $`j + k` upper parameters is
the convolution over $`F^x` of that with {lean}`j` upper parameters and the hyper-Kloosterman sums
of rank {lean}`k`:
$`H_{j+k}(\psi, b) = \sum_{u \in F^x} H_j(\psi, u) \operatorname{Kl}_k(\psi, u^{-1} b)`. -/
theorem quadraticHypergeometricSum_add [Fintype F] [DecidableEq F] (j k : ℕ) (ψ : AddChar F K)
    (b : Fˣ) :
    quadraticHypergeometricSum F (j + k) ψ b =
      ∑ u : Fˣ, quadraticHypergeometricSum F j ψ u * hyperKloosterman F k ψ (u⁻¹ * b) := by
  rw [quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman]
  simp_rw [quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  -- substitute `u ↦ u y⁻¹` in the convolution of the hyper-Kloosterman sums at `b y`
  rw [hyperKloosterman_add, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun u ↦ ?_
  rw [Equiv.coe_mulRight, inv_mul_cancel_right,
    show (u * y⁻¹)⁻¹ * b = u⁻¹ * (b * y) by simp only [mul_inv_rev, inv_inv]; ac_rfl]
  ring

/-- In odd characteristic, for the trivial additive character, the quadratic hypergeometric sum
with at least one upper parameter vanishes. -/
@[simp]
theorem quadraticHypergeometricSum_one_addChar_succ (hF : ringChar F ≠ 2) (N : ℕ) (b : F) :
    quadraticHypergeometricSum F (N + 1) (1 : AddChar F K) b = 0 := by
  classical
  have := Fintype.ofFinite F
  rcases eq_or_ne b 0 with rfl | hb
  · exact quadraticHypergeometricSum_zero_right _ _
  have hsum : ∑ y : Fˣ, (quadraticChar F y : K) = 0 := by
    have h := Fintype.sum_eq_add_sum_units fun y : F ↦ (quadraticChar F y : K)
    rwa [← Int.cast_sum, quadraticChar_sum_zero hF, quadraticChar_zero, Int.cast_zero, zero_add,
      eq_comm] at h
  -- the twist `∑_y ρ(y) Kl_{N+1}(1, b y)` is `(#F - 1) ^ N ∑_y ρ(y) = 0`
  rw [← Units.val_mk0 hb, quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman]
  simp only [one_apply, mul_one, hyperKloosterman_one_addChar_succ, ← sum_mul, hsum,
    zero_mul]

end TauCeti
