/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Data.Set.Operations
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions of groups with zero

The scalar rescaling identity {forward}`TauCeti.div_mul_smul_smul_cancel_left` cancels a nonzero
factor in the denominator against a scalar action, including when the remaining denominator is zero.
An action commuting with a scalar action with zero fixes $`0`
({forward}`TauCeti.smul_zero_of_smulCommClass`). If $`t` is the preimage of $`s` under scaling by a
nonzero $`r`, then $`s` is the preimage of $`t` under scaling by $`r^{-1}`
({forward}`TauCeti.eq_preimage_inv_smul_of_eq_preimage_smul₀`).

Rescaling a pair $`(d, v)` by a nonzero factor does not change its velocity $`d^{-1} \cdot v`
({forward}`Prod.inv_fst_smul_snd_smul`). Subtracting $`r \cdot b` in the second component of a pair
is subtracting $`r \cdot (0, b)` ({forward}`Prod.mk_sub_smul`).
-/

public section

namespace TauCeti

/-- Rescaling $`k \cdot v` by $`a / (k \cdot b)` is rescaling {lean}`v` by $`a / b`. -/
theorem div_mul_smul_smul_cancel_left {K M : Type*} [GroupWithZero K] [MulAction K M]
    {k : K} (hk : k ≠ 0) (a b : K) (v : M) :
    (a / (k * b)) • k • v = (a / b) • v := by
  rw [smul_smul, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hk]

open scoped Pointwise in
/-- If {lean}`t` is the preimage of {lean}`s` under scaling by a nonzero element {lean}`r` of a
group with zero, then {lean}`s` is the preimage of {lean}`t` under scaling by $`r^{-1}`. -/
theorem eq_preimage_inv_smul_of_eq_preimage_smul₀ {G₀ X : Type*} [GroupWithZero G₀]
    [MulAction G₀ X] {r : G₀} (hr : r ≠ 0) {s t : Set X} (h : t = (r • ·) ⁻¹' s) :
    s = (r⁻¹ • ·) ⁻¹' t := by
  rw [h, Set.preimage_smul_inv₀ hr, Set.preimage_smul₀ hr, smul_inv_smul₀ hr]

/-- An action commuting with a scalar action with zero fixes $`0`:
$`m \cdot 0 = m \cdot (0 \cdot 0) = 0`. -/
theorem smul_zero_of_smulCommClass (R : Type*) {M α : Type*} [Zero R] [Zero α]
    [SMulWithZero R α] [SMul M α] [SMulCommClass M R α] (m : M) : m • (0 : α) = 0 := by
  rw [← zero_smul R (0 : α), smul_comm, zero_smul, zero_smul]

end TauCeti

/-- Rescaling a pair $`(d, v)` by a nonzero factor does not change the velocity $`d^{-1} \cdot v`.
-/
theorem Prod.inv_fst_smul_snd_smul {R M : Type*} [GroupWithZero R] [MulAction R M] {a : R}
    (ha : a ≠ 0) (z : R × M) : (a • z).1⁻¹ • (a • z).2 = z.1⁻¹ • z.2 := by
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, mul_smul, inv_smul_smul₀ ha]

/-- Subtracting $`r \cdot b` in the second component of the pair $`(x, a)` is subtracting
$`r \cdot (0, b)`: $`(x, a - r \cdot b) = (x, a) - r \cdot (0, b)`. -/
theorem Prod.mk_sub_smul {R M N : Type*} [AddGroup M] [AddGroup N] [SMulZeroClass R M]
    [SMul R N] (x : M) (a b : N) (r : R) : (x, a - r • b) = (x, a) - r • ((0 : M), b) := by
  ext <;> simp
