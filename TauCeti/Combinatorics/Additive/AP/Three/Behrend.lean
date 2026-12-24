/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import TauCeti.Algebra.Order.BigOperators.WeightedMean
import scripts.DocRoles

set_option doc.verso true

/-!
# Complements to Behrend's construction

Facts about Mathlib's {name}`Behrend.map`, which reads a vector
$`x \colon \operatorname{Fin}(n) \to \mathbb{N}` as the base-$`d` digits of the natural number
$`\sum_k x_k d^k`.

## Main results

* {forward}`Behrend.map_lt_pow`: if every coordinate of $`x` is less than $`d`, then
  {forward_lean}`Behrend.map d x` is less than $`d^n`.
* {forward}`Behrend.smul_apply_lt`, {forward}`Behrend.sum_smul_apply_lt`: if $`c(d - 1) < D`, resp.
  $`(\sum_i a_i)(d - 1) < D`, the coordinates of $`c w`, resp. of $`\sum_i a_i v_i`, are below $`D`
  for digit vectors $`w, v_i \in \{0, \ldots, d - 1\}^n`.
* {forward}`Behrend.sum_smul_eq_of_sum_mul_map_eq`: if $`(\sum_i a_i)(d - 1) < D`, a relation
  $`\sum_i a_i \operatorname{map}(D, v_i) = (\sum_i a_i) \operatorname{map}(D, w)` between digit
  vectors $`v_i, w \in \{0, \ldots, d - 1\}^n` holds digitwise: $`\sum_i a_i v_i = (\sum_i a_i) w`.
* {forward}`Behrend.eq_of_sum_mul_map_eq`: if moreover all $`a_i > 0` and the $`v_i` and $`w` lie on
  one sphere {forward_lean}`Behrend.sphere n d R`, then every $`v_i = w`, since
  $`\sum_i a_i \|v_i - w\|^2 = 0`.
-/

public section

open Finset

namespace Behrend

/-- If every coordinate of {lean}`x` is less than {lean}`d`, then {lean}`Behrend.map d x < d ^ n`.
-/
theorem map_lt_pow {n d : ℕ} {x : Fin n → ℕ} (hx : ∀ k, x k < d) : map d x < d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (x := x ∘ Fin.succ) fun k => hx k.succ
    have h0 := hx 0
    rw [map_succ', pow_succ]
    linarith [Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)]

/-- *The digit bound for a multiple.* If $`c(d - 1) < D`, the coordinates of $`c w` are below
{lean}`D` for $`w \in \{0, \ldots, d - 1\}^n`. -/
theorem smul_apply_lt {n d D c : ℕ} (hD : c * (d - 1) < D) {w : Fin n → ℕ} (hw : w ∈ box n d)
    (j : Fin n) : (c • w) j < D :=
  (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (mem_box.1 hw j))).trans_lt hD

/-- *The digit bound for a weighted sum.* If $`(\sum_i a_i)(d - 1) < D`, the coordinates of
$`\sum_i a_i v_i` are below {lean}`D` for $`v_i \in \{0, \ldots, d - 1\}^n`. -/
theorem sum_smul_apply_lt {ι : Type*} [Fintype ι] {n d D : ℕ} {a : ι → ℕ}
    (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} (hv : ∀ i, v i ∈ box n d) (j : Fin n) :
    (∑ i, a i • v i) j < D := by
  simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine lt_of_le_of_lt ?_ hD
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (mem_box.1 (hv i) j))

/-- *The digit step.* If $`(\sum_i a_i)(d - 1) < D`, vectors $`v_i, w \in \{0, \ldots, d - 1\}^n`
whose base-{lean}`D` readings satisfy
$`\sum_i a_i \operatorname{map}(D, v_i) = (\sum_i a_i) \operatorname{map}(D, w)` satisfy
$`\sum_i a_i v_i = (\sum_i a_i) w`, since all digits of both sides are below {lean}`D`. -/
theorem sum_smul_eq_of_sum_mul_map_eq {ι : Type*} [Fintype ι] {n d D : ℕ} {a : ι → ℕ}
    (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} {w : Fin n → ℕ} (hv : ∀ i, v i ∈ box n d)
    (hw : w ∈ box n d) (h : ∑ i, a i * map D (v i) = (∑ i, a i) * map D w) :
    ∑ i, a i • v i = (∑ i, a i) • w := by
  refine map_injOn (d := D) (sum_smul_apply_lt hD hv) (smul_apply_lt hD hw) ?_
  simpa only [map_sum, map_nsmul, smul_eq_mul] using h

/-- *Behrend's sphere step for weighted means.* Let $`v_i` and {lean}`w` lie on the sphere
{lean}`Behrend.sphere n d R`, let all $`a_i > 0` and $`(\sum_i a_i)(d - 1) < D`. If the
base-{lean}`D` readings satisfy
$`\sum_i a_i \operatorname{map}(D, v_i) = (\sum_i a_i) \operatorname{map}(D, w)`, then every
$`v_i = w`. -/
theorem eq_of_sum_mul_map_eq {ι : Type*} [Fintype ι] {n d D R : ℕ} {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hD : (∑ i, a i) * (d - 1) < D) {v : ι → Fin n → ℕ} {w : Fin n → ℕ}
    (hv : ∀ i, v i ∈ sphere n d R) (hw : w ∈ sphere n d R)
    (h : ∑ i, a i * map D (v i) = (∑ i, a i) * map D w) : ∀ i, v i = w := by
  have hsum := sum_smul_eq_of_sum_mul_map_eq hD (fun i => sphere_subset_box (hv i))
    (sphere_subset_box hw) h
  simp only [sphere, mem_filter] at hv hw
  have heq := TauCeti.eq_of_sum_mul_eq_of_sum_sq_eq (a := fun i => (a i : ℤ))
    (fun i => by exact_mod_cast ha i) (v := fun i j => (v i j : ℤ)) (w := fun j => (w j : ℤ))
    (fun i => by exact_mod_cast (hv i).2.trans hw.2.symm) fun j => by
      have := congrFun hsum j
      simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
  exact fun i => funext fun j => by exact_mod_cast congrFun (heq i) j

end Behrend
