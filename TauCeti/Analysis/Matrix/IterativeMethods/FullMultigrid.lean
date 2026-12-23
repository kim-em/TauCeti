/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.LinearRecurrence.GeometricGrowth
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The full multigrid error and work recursions

Full multigrid computes approximations {forward_lean}`ûₖ` on a sequence of nested grids with mesh
sizes $`h_k = 2 h_{k+1}`: the coarsest problem is solved exactly, and on each finer level
$`\hat{u}_{k+1}` is obtained from the prolongation of {forward_lean}`ûₖ` by $`r` iterations of a
level iteration contracting the error by $`\zeta`. With $`\rho = \zeta^r` and $`c h_{k+1}` a bound
on the distance between the discrete solutions on consecutive levels, the errors $`e_k` satisfy
$`e_0 = 0` and $`e_{k+1} \le \rho (c h_{k+1} + e_k)`. This file solves this scalar recursion: when
$`2 \rho < 1`, the error at every level is of the order of the mesh size,
$`e_k \le c \rho / (1 - 2 \rho) h_k`, which is the scalar step of the convergence theorem of full
multigrid.

If the nonnegative level sizes grow geometrically by a factor of four up to a uniform constant, the
work of one cycle and the accumulated work of full multigrid are bounded by multiples of the current
level size, provided the number of recursive coarse cycles is less than four, the cycle work
satisfies $`W_0 \le C n_0` and $`W_{k+1} \le C n_{k+1} + p W_k` with $`C, p \ge 0`, and the
accumulated work satisfies $`Wh_0 \le r W_0` and $`Wh_{k+1} \le Wh_k + r W_{k+1}` with $`r \ge 0`.

The geometric-sum forms hold over ordered commutative semirings, and with equality over every
commutative semiring; the final bound is stated over a linearly ordered field.

## Main declarations

* {forward}`TauCeti.fullMultigrid_dyadic_error_le_geom_sum`: for $`\rho \ge 0`, $`e_0 \le 0`,
  halving mesh sizes and $`e_{k+1} \le \rho (c h_{k+1} + e_k)`, the error satisfies
  $`e_k \le c \rho \left(\sum_{i < k} (2 \rho)^i\right) h_k`.
* {forward}`TauCeti.fullMultigrid_dyadic_error_eq_geom_sum`: when $`e_0 = 0` and the recursion holds
  with equality, $`e_k = c \rho \left(\sum_{i < k} (2 \rho)^i\right) h_k`, so the previous bound is
  attained.
* {forward}`TauCeti.fullMultigrid_dyadic_error_le`: if moreover $`c \ge 0`, $`h_0 \ge 0` and
  $`2 \rho < 1`, then $`e_k \le c \rho / (1 - 2 \rho) h_k` for every $`k`.

* {forward}`TauCeti.fullMultigrid_work_le`: for geometric level growth and the work recursions
  above, bounds both the work of one cycle and the accumulated work of full multigrid by
  constants times the level size.

## References

* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2008, Theorem 6.7.1 and its proof, p. 170,
  and the proof of Proposition 6.7.4 with (6.7.3), (6.7.5)–(6.7.6), p. 171.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), [NASC/Multilevel.lean][Multilevel]
  (commit 609a366), for a related full multigrid error recursion.

[Multilevel]: https://github.com/bjbraams/lean-NASC/blob/609a3666274affdcb167952718103215fe94431e/NASC/Multilevel.lean
-/

public section

open Finset

namespace TauCeti

variable {α : Type*}

/-- The algebraic step of the full multigrid recursion: with $`h_k = 2 h_{k+1}`, adding the level
discrepancy $`c h_{k+1}` to the bound $`c \rho \left(\sum_{i < k} (2 \rho)^i\right) h_k` and
contracting by {lean}`ρ` gives the bound at the next level. -/
private theorem fullMultigrid_dyadic_step [CommSemiring α] {h : ℕ → α} {c ρ : α} {k : ℕ}
    (hh : h k = 2 * h (k + 1)) :
    ρ * (c * h (k + 1) + c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k) =
      c * ρ * (∑ i ∈ range (k + 1), (2 * ρ) ^ i) * h (k + 1) := by
  rw [geom_sum_succ, hh]
  ring

/-- *The full multigrid recursion, geometric-sum form.* Let $`\rho \ge 0` and let the mesh sizes
halve, $`h_k = 2 h_{k+1}`. If $`e_0 \le 0` and $`e_{k+1} \le \rho (c h_{k+1} + e_k)` for every
{lean}`k`, then $`e_k \le c \rho \left(\sum_{i < k} (2 \rho)^i\right) h_k` for every {lean}`k`. -/
theorem fullMultigrid_dyadic_error_le_geom_sum [CommSemiring α] [PartialOrder α]
    [IsOrderedRing α] {e h : ℕ → α} {c ρ : α} (hρ : 0 ≤ ρ) (hh : ∀ k, h k = 2 * h (k + 1))
    (he0 : e 0 ≤ 0) (he : ∀ k, e (k + 1) ≤ ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k ≤ c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k := by
  induction k with
  | zero => simpa using he0
  | succ k ih =>
    calc e (k + 1) ≤ ρ * (c * h (k + 1) + e k) := he k
      _ ≤ ρ * (c * h (k + 1) + c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k) := by gcongr
      _ = _ := fullMultigrid_dyadic_step (hh k)

/-- *The full multigrid recursion with equality.* Let the mesh sizes halve, $`h_k = 2 h_{k+1}`.
If $`e_0 = 0` and $`e_{k+1} = \rho (c h_{k+1} + e_k)` for every {lean}`k`, then
$`e_k = c \rho \left(\sum_{i < k} (2 \rho)^i\right) h_k` for every {lean}`k`. -/
theorem fullMultigrid_dyadic_error_eq_geom_sum [CommSemiring α] {e h : ℕ → α} {c ρ : α}
    (hh : ∀ k, h k = 2 * h (k + 1)) (he0 : e 0 = 0)
    (he : ∀ k, e (k + 1) = ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k = c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k := by
  induction k with
  | zero => simpa using he0
  | succ k ih => rw [he k, ih, fullMultigrid_dyadic_step (hh k)]

/-- *The full multigrid error bound* (Brenner–Scott, proof of Theorem 6.7.1). Let $`c \ge 0`,
$`\rho \ge 0` with $`2 \rho < 1`, and let the mesh sizes satisfy $`h_0 \ge 0` and
$`h_k = 2 h_{k+1}`. If $`e_0 \le 0` and $`e_{k+1} \le \rho (c h_{k+1} + e_k)` for every {lean}`k`,
then $`e_k \le c \rho / (1 - 2 \rho) h_k` for every {lean}`k`. For full multigrid, $`\rho = \zeta^r`
is the contraction of $`r` steps of a level iteration with contraction number $`\zeta`. -/
theorem fullMultigrid_dyadic_error_le [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {e h : ℕ → α} {c ρ : α} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρ2 : 2 * ρ < 1) (hh0 : 0 ≤ h 0)
    (hh : ∀ k, h k = 2 * h (k + 1)) (he0 : e 0 ≤ 0)
    (he : ∀ k, e (k + 1) ≤ ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k ≤ c * ρ / (1 - 2 * ρ) * h k := by
  have hhk : 0 ≤ h k := by
    induction k with
    | zero => exact hh0
    | succ k ih => exact nonneg_of_mul_nonneg_right (hh k ▸ ih) two_pos
  have hsum : ∑ i ∈ range k, (2 * ρ) ^ i ≤ 1 / (1 - 2 * ρ) := by
    simpa only [range_eq_Ico, pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := k)
      (by positivity) hρ2
  calc e k ≤ c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k :=
        fullMultigrid_dyadic_error_le_geom_sum hρ hh he0 he k
    _ ≤ c * ρ * (1 / (1 - 2 * ρ)) * h k := by gcongr
    _ = c * ρ / (1 - 2 * ρ) * h k := by rw [mul_one_div]

/-- *The full multigrid work bound* (Brenner–Scott, proof of Proposition 6.7.4). Let the level sizes
$`n_k` be nonnegative with $`4^k n_j \le d 4^j n_k` for $`j \le k`. Let $`C, r \ge 0` and
$`0 \le p < 4`. If the cycle work satisfies $`W_0 \le C n_0` and $`W_{k+1} \le C n_{k+1} + p W_k`,
and the full multigrid work satisfies $`Wh_0 \le r W_0` and $`Wh_{k+1} \le Wh_k + r W_{k+1}`, then
both work sequences are bounded linearly in the level size, with $`W_k \le 4 C d / (4 - p) n_k` and
$`Wh_k \le 16 r C d^2 / (3 (4 - p)) n_k`. -/
theorem fullMultigrid_work_le [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {n W Wh : ℕ → α} {C d p r : α} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp : p < 4) (hn0 : ∀ k, 0 ≤ n k)
    (hn : ∀ j k, j ≤ k → (4 : α) ^ k * n j ≤ d * 4 ^ j * n k)
    (hW0 : W 0 ≤ C * n 0) (hW : ∀ k, W (k + 1) ≤ C * n (k + 1) + p * W k)
    (hWh0 : Wh 0 ≤ r * W 0) (hWh : ∀ k, Wh (k + 1) ≤ Wh k + r * W (k + 1))
    (k : ℕ) : W k ≤ 4 * C * d / (4 - p) * n k ∧
      Wh k ≤ 16 * r * C * d ^ 2 / (3 * (4 - p)) * n k := by
  have hgap : 0 < 4 - p := sub_pos.mpr hp
  have hcycle := le_mul_of_affine_recursion_of_geometric_growth hC hp0 hp hn0 hn hW0 hW
  refine ⟨hcycle k, ?_⟩
  by_cases hd : d < 0
  · -- A negative growth factor is possible only when all level sizes vanish.
    have hnz (j : ℕ) : n j = 0 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ (by positivity : (0 : α) < 4 ^ j)) (hn0 j)
      rw [mul_zero]
      exact (hn j j le_rfl).trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd.le (by positivity))
          (hn0 j))
    have hlevel (j : ℕ) : r * W j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr (by simpa [hnz j] using hcycle j)
    have hzero : Wh k ≤ 0 := by
      simpa using le_mul_of_affine_recursion_of_geometric_growth (C := 0) (p := 1)
        (q := 4) (d := d) (n := n) le_rfl zero_le_one (by norm_num) hn0 hn
        (by simpa using hWh0.trans (hlevel 0)) (fun j ↦ by
          simpa using (hWh j).trans (add_le_of_nonpos_right (hlevel (j + 1)))) k
    simpa [hnz k] using hzero
  have hd' : 0 ≤ d := le_of_not_gt hd
  let D := r * (4 * C * d / (4 - p))
  have hD : 0 ≤ D := mul_nonneg hr (div_nonneg (by positivity) hgap.le)
  have hlevel (j : ℕ) : r * W j ≤ D * n j := calc
    r * W j ≤ r * (4 * C * d / (4 - p) * n j) := mul_le_mul_of_nonneg_left (hcycle j) hr
    _ = D * n j := by simp only [D, mul_assoc]
  calc Wh k ≤ 4 * D * d / (4 - 1) * n k :=
        le_mul_of_affine_recursion_of_geometric_growth hD zero_le_one (by norm_num)
          hn0 hn (hWh0.trans (hlevel 0))
          (fun j ↦ by
            simpa only [one_mul, add_comm] using
              (hWh j).trans (add_le_add_right (hlevel (j + 1)) (Wh j))) k
    _ = 16 * r * C * d ^ 2 / (3 * (4 - p)) * n k := by
      simp only [D, div_eq_mul_inv, mul_inv_rev]
      ring

end TauCeti
