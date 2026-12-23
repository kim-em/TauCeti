/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate series for Tate uniformisation

For a unit $`q` of norm less than one in a complete normed field, the
classical Tate coordinates are

$`X(u) = \sum_{n \in \mathbb{Z}} q^nu / (1 - q^nu)^2 - 2 s_1(q)`,
$`Y(u) = \sum_{n \in \mathbb{Z}} (q^nu)^2 / (1 - q^nu)^3 + s_1(q)`.

This file proves convergence of both bilateral series and of the one-sided series into which they
split, their invariance under $`u \mapsto qu`, and the inversion laws $`X(u^{-1}) = X(u)` and
$`Y(u^{-1}) = -Y(u) - X(u)`. These are the analytic coordinates used to construct the map from the
multiplicative group modulo $`q^{\mathbb{Z}}` to the Tate curve over a non-archimedean field. The
Weierstrass equation and the homomorphism property are not proved here.

The coordinates are intended for $`u \notin q^{\mathbb{Z}}`. The definitions are total: at an
element of $`q^{\mathbb{Z}}`, the summand with zero denominator is zero by the field's inverse
convention. Such values do not represent the point at infinity and are not asserted to lie on the
curve. Convergence and the reindexing identities hold even with this convention.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, V.3.
* J. Tate, _A review of non-Archimedean elliptic functions_ (1995).
-/

public section

open Filter Topology

namespace TauCeti

section Field

variable {K : Type*} [Field K]

private def xTerm (x : K) : K := x / (1 - x) ^ 2
private def yTerm (x : K) : K := x ^ 2 / (1 - x) ^ 3

private theorem xTerm_zpow_neg (q u : Kˣ) (n : ℤ) :
    xTerm ((q : K) ^ (-n) * (u : K)) = xTerm ((q : K) ^ n * (u : K)⁻¹) := by
  rw [zpow_neg]
  simpa only [xTerm, mul_inv, inv_inv] using
    inv_div_one_sub_inv_sq ((q : K) ^ n * (u : K)⁻¹)

private theorem yTerm_zpow_neg (q u : Kˣ) (n : ℤ) :
    yTerm ((q : K) ^ (-n) * (u : K)) =
      -yTerm ((q : K) ^ n * (u : K)⁻¹) - xTerm ((q : K) ^ n * (u : K)⁻¹) := by
  rw [zpow_neg]
  simpa only [yTerm, xTerm, mul_inv, inv_inv] using
    inv_sq_div_one_sub_inv_cube_eq_neg_sub ((q : K) ^ n * (u : K)⁻¹)

end Field

variable {K : Type*} [NormedField K]

/-- The first Tate coordinate series, for a multiplicative parameter {lean}`u`.
It gives a uniformisation coordinate when $`\|q\| < 1` and $`u \notin q^{\mathbb{Z}}`; at a pole its
zero-denominator summand is totalised to zero. -/
noncomputable def tateUniformizationX (q u : Kˣ) : K :=
  (∑' n : ℤ, (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) -
    2 * divisorSumAt 1 (q : K)

/-- The second Tate coordinate series. The same convergence and pole conventions as
{name}`tateUniformizationX` apply. -/
noncomputable def tateUniformizationY (q u : Kˣ) : K :=
  (∑' n : ℤ, ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3) +
    divisorSumAt 1 (q : K)

/-- The series formula for the first Tate coordinate. -/
theorem tateUniformizationX_def (q u : Kˣ) :
    tateUniformizationX q u =
      (∑' n : ℤ, (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) -
        2 * divisorSumAt 1 (q : K) := (rfl)

/-- The series formula for the second Tate coordinate. -/
theorem tateUniformizationY_def (q u : Kˣ) :
    tateUniformizationY q u =
      (∑' n : ℤ, ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3) +
        divisorSumAt 1 (q : K) := (rfl)

/-- The first Tate coordinate is constant on the multiplicative cosets of $`q^{\mathbb{Z}}`. -/
@[simp]
theorem tateUniformizationX_zpow_mul (q u : Kˣ) (k : ℤ) :
    tateUniformizationX q (q ^ k * u) = tateUniformizationX q u := by
  rw [tateUniformizationX_def, tateUniformizationX_def]
  congr 1
  have h := (Equiv.addRight k).tsum_eq
    (fun n : ℤ ↦ (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2)
  simpa [zpow_add₀ q.ne_zero, mul_assoc] using h

/-- The second Tate coordinate is constant on the multiplicative cosets of $`q^{\mathbb{Z}}`. -/
@[simp]
theorem tateUniformizationY_zpow_mul (q u : Kˣ) (k : ℤ) :
    tateUniformizationY q (q ^ k * u) = tateUniformizationY q u := by
  rw [tateUniformizationY_def, tateUniformizationY_def]
  congr 1
  have h := (Equiv.addRight k).tsum_eq
    (fun n : ℤ ↦ ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3)
  simpa [zpow_add₀ q.ne_zero, mul_assoc] using h

/-- Multiplication of the parameter by {lean}`q` leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_self_mul (q u : Kˣ) :
    tateUniformizationX q (q * u) = tateUniformizationX q u := by
  simpa using tateUniformizationX_zpow_mul q u 1

/-- Multiplication of the parameter by {lean}`q` leaves the second Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_self_mul (q u : Kˣ) :
    tateUniformizationY q (q * u) = tateUniformizationY q u := by
  simpa using tateUniformizationY_zpow_mul q u 1

/-- Multiplication of the parameter by a natural power of {lean}`q` leaves the first Tate
coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_pow_mul (q u : Kˣ) (n : ℕ) :
    tateUniformizationX q (q ^ n * u) = tateUniformizationX q u := by
  simpa only [zpow_natCast] using tateUniformizationX_zpow_mul q u n

/-- Multiplication of the parameter by a natural power of {lean}`q` leaves the second Tate
coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_pow_mul (q u : Kˣ) (n : ℕ) :
    tateUniformizationY q (q ^ n * u) = tateUniformizationY q u := by
  simpa only [zpow_natCast] using tateUniformizationY_zpow_mul q u n

/-- Multiplication of the parameter by $`q^{-1}` leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_inv_mul (q u : Kˣ) :
    tateUniformizationX q (q⁻¹ * u) = tateUniformizationX q u := by
  simpa only [zpow_neg_one] using tateUniformizationX_zpow_mul q u (-1)

/-- Multiplication of the parameter by $`q^{-1}` leaves the second Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_inv_mul (q u : Kˣ) :
    tateUniformizationY q (q⁻¹ * u) = tateUniformizationY q u := by
  simpa only [zpow_neg_one] using tateUniformizationY_zpow_mul q u (-1)

/-- Inverting the multiplicative parameter leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_inv (q u : Kˣ) :
    tateUniformizationX q u⁻¹ = tateUniformizationX q u := by
  rw [tateUniformizationX_def, tateUniformizationX_def]
  congr 1
  have h := (Equiv.neg ℤ).tsum_eq
    (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K)))
  simp only [Equiv.neg_apply] at h
  simp_rw [xTerm_zpow_neg] at h
  simpa only [xTerm, Units.val_inv_eq_inv_val] using h

variable [CompleteSpace K]

private theorem summable_xTerm_nat (q : K) (hq : ‖q‖ < 1) (u : K) :
    Summable (fun n : ℕ ↦ xTerm (q ^ n * u)) := by
  have hp : Tendsto (fun n : ℕ ↦ q ^ n * u) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const u
  have hs : Summable (fun n : ℕ ↦ ‖q ^ n * u‖) := by
    simpa only [norm_mul] using
      (_root_.summable_norm_geometric_of_norm_lt_one hq).mul_right ‖u‖
  have hi : Tendsto (fun n : ℕ ↦ ((1 - q ^ n * u) ^ 2)⁻¹) cofinite (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : K))).sub hp).pow 2 |>.inv₀ (by simp)
  simpa only [xTerm, div_eq_mul_inv] using hs.mul_tendsto_const hi

private theorem summable_yTerm_nat (q : K) (hq : ‖q‖ < 1) (u : K) :
    Summable (fun n : ℕ ↦ yTerm (q ^ n * u)) := by
  have hp : Tendsto (fun n : ℕ ↦ q ^ n * u) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const u
  have hs : Summable (fun n : ℕ ↦ ‖q ^ n * u‖) := by
    simpa only [norm_mul] using
      (_root_.summable_norm_geometric_of_norm_lt_one hq).mul_right ‖u‖
  have hi : Tendsto (fun n : ℕ ↦ q ^ n * u / (1 - q ^ n * u) ^ 3) cofinite (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using
      hp.div (((tendsto_const_nhds (x := (1 : K))).sub hp).pow 3) (by simp)
  simpa only [yTerm, pow_two, div_eq_mul_inv, mul_assoc] using hs.mul_tendsto_const hi

/-- The bilateral series defining the first Tate coordinate converges for every unit {lean}`u`
when $`\|q\| < 1`. -/
theorem summable_tateUniformizationX (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    Summable (fun n : ℤ ↦ (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) := by
  suffices h : Summable (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K))) by
    simpa only [xTerm] using h
  apply Summable.of_nat_of_neg
  · simpa only [zpow_natCast] using summable_xTerm_nat (q : K) hq (u : K)
  · simpa only [xTerm_zpow_neg, zpow_natCast] using
      summable_xTerm_nat (q : K) hq (u : K)⁻¹

/-- The bilateral series defining the second Tate coordinate converges for every unit {lean}`u`
when $`\|q\| < 1`. -/
theorem summable_tateUniformizationY (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    Summable (fun n : ℤ ↦ ((q : K) ^ n * (u : K)) ^ 2 /
      (1 - (q : K) ^ n * (u : K)) ^ 3) := by
  suffices h : Summable (fun n : ℤ ↦ yTerm ((q : K) ^ n * (u : K))) by
    simpa only [yTerm] using h
  apply Summable.of_nat_of_neg
  · simpa only [zpow_natCast] using summable_yTerm_nat (q : K) hq (u : K)
  · simpa only [yTerm_zpow_neg, zpow_natCast] using
      (summable_yTerm_nat (q : K) hq (u : K)⁻¹).neg.sub
        (summable_xTerm_nat (q : K) hq (u : K)⁻¹)

/-- The one-sided series $`\sum_{n \ge 1} q^nw / (1 - q^nw)^2` of
{forward}`tateUniformizationX_eq_tsum_nat` converges for every {lean}`w` when $`\|q\| < 1`; there
{lean}`w` is $`u` or $`u^{-1}`. -/
theorem summable_tateUniformizationX_nat (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ q ^ (n + 1) * w / (1 - q ^ (n + 1) * w) ^ 2 :=
  (summable_nat_add_iff 1).mpr (summable_xTerm_nat q hq w)

/-- The one-sided series $`\sum_{n \ge 1} (q^nw)^2 / (1 - q^nw)^3` of
{forward}`tateUniformizationY_eq_tsum_nat` converges for every {lean}`w` when $`\|q\| < 1`; there
{lean}`w` is $`u`. -/
theorem summable_tateUniformizationY_nat (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ (q ^ (n + 1) * w) ^ 2 / (1 - q ^ (n + 1) * w) ^ 3 :=
  (summable_nat_add_iff 1).mpr (summable_yTerm_nat q hq w)

/-- The one-sided series $`\sum_{n \ge 1} -q^nw / (1 - q^nw)^3` of
{forward}`tateUniformizationY_eq_tsum_nat`, which collects the terms of negative index, converges
for every {lean}`w` when $`\|q\| < 1`; there {lean}`w` is $`u^{-1}`. -/
theorem summable_tateUniformizationY_nat_neg (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ -(q ^ (n + 1) * w) / (1 - q ^ (n + 1) * w) ^ 3 :=
  ((summable_tateUniformizationY_nat q hq w).neg.sub
    (summable_tateUniformizationX_nat q hq w)).congr fun _ ↦
      ((inv_sq_div_one_sub_inv_cube _).symm.trans (inv_sq_div_one_sub_inv_cube_eq_neg_sub _)).symm

/-- The first Tate coordinate as its central term plus two one-sided series:
$`X(u) = u / (1 - u)^2 + \sum_{n \ge 1} q^nu / (1 - q^nu)^2 + \sum_{n \ge 1} q^nu^{-1} / (1 - q^nu^{-1})^2 - 2 s_1(q)`.
-/
theorem tateUniformizationX_eq_tsum_nat (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationX q u =
      (u : K) / (1 - u) ^ 2 +
        ∑' n : ℕ, (q : K) ^ (n + 1) * u / (1 - (q : K) ^ (n + 1) * u) ^ 2 +
        ∑' n : ℕ, (q : K) ^ (n + 1) * (u : K)⁻¹ / (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 2 -
        2 * divisorSumAt 1 (q : K) := by
  have e (n : ℤ) : (q : K) ^ (-n) * u / (1 - (q : K) ^ (-n) * u) ^ 2 =
      (q : K) ^ n * (u : K)⁻¹ / (1 - (q : K) ^ n * (u : K)⁻¹) ^ 2 := by
    simpa only [xTerm] using xTerm_zpow_neg q u n
  rw [tateUniformizationX_def, tsum_int_eq_zero_add_tsum_pnat (summable_tateUniformizationX q hq u),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ (q : K) ^ (n : ℤ) * u / (1 - (q : K) ^ (n : ℤ) * u) ^ 2),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ (q : K) ^ (-(n : ℤ)) * u / (1 - (q : K) ^ (-(n : ℤ)) * u) ^ 2)]
  simp only [e, zpow_natCast, zpow_zero, one_mul]

/-- The second Tate coordinate as its central term plus two one-sided series:
$`Y(u) = u^2 / (1 - u)^3 + \sum_{n \ge 1} (q^nu)^2 / (1 - q^nu)^3 - \sum_{n \ge 1} q^nu^{-1} / (1 - q^nu^{-1})^3 + s_1(q)`.
-/
theorem tateUniformizationY_eq_tsum_nat (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationY q u =
      (u : K) ^ 2 / (1 - u) ^ 3 +
        ∑' n : ℕ, ((q : K) ^ (n + 1) * u) ^ 2 / (1 - (q : K) ^ (n + 1) * u) ^ 3 +
        ∑' n : ℕ, -((q : K) ^ (n + 1) * (u : K)⁻¹) / (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 3 +
        divisorSumAt 1 (q : K) := by
  have e (n : ℤ) : ((q : K) ^ (-n) * u) ^ 2 / (1 - (q : K) ^ (-n) * u) ^ 3 =
      -((q : K) ^ n * (u : K)⁻¹) / (1 - (q : K) ^ n * (u : K)⁻¹) ^ 3 := by
    rw [← inv_sq_div_one_sub_inv_cube, zpow_neg, mul_inv, inv_inv]
  rw [tateUniformizationY_def, tsum_int_eq_zero_add_tsum_pnat (summable_tateUniformizationY q hq u),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ ((q : K) ^ (n : ℤ) * u) ^ 2 / (1 - (q : K) ^ (n : ℤ) * u) ^ 3),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ ((q : K) ^ (-(n : ℤ)) * u) ^ 2 / (1 - (q : K) ^ (-(n : ℤ)) * u) ^ 3)]
  simp only [e, zpow_natCast, zpow_zero, one_mul]

/-- Inversion gives the negation formula of the Tate equation $`y^2 + xy = x^3 + a_4x + a_6`:
$`Y(u^{-1}) = -Y(u) - X(u)`. -/
@[simp]
theorem tateUniformizationY_inv (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationY q u⁻¹ = -tateUniformizationY q u - tateUniformizationX q u := by
  have hx := summable_tateUniformizationX q hq u
  have hy := summable_tateUniformizationY q hq u
  have h := (Equiv.neg ℤ).tsum_eq
    (fun n : ℤ ↦ yTerm ((q : K) ^ n * (u⁻¹ : Kˣ)))
  simp only [Equiv.neg_apply] at h
  simp_rw [yTerm_zpow_neg, Units.val_inv_eq_inv_val, inv_inv] at h
  have hys : Summable (fun n : ℤ ↦ -yTerm ((q : K) ^ n * (u : K))) := by
    simpa only [yTerm] using hy.neg
  have hxs : Summable (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K))) := by
    simpa only [xTerm] using hx
  rw [hys.tsum_sub hxs, tsum_neg] at h
  simp only [tateUniformizationY_def, tateUniformizationX_def, yTerm, xTerm,
    Units.val_inv_eq_inv_val] at h ⊢
  rw [← h]
  ring

end TauCeti
