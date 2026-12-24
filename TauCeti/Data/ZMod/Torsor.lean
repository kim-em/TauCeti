/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Basic

import TauCeti.Data.ZMod.FinEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsors under {forward_lean}`ZMod n`

A torsor under {forward_lean}`ZMod n` is finite exactly when $`n \ne 0`. Every point is reachable by
unit shifts in either direction, so a function invariant under shifting by $`1` is constant.
Products and sums over a finite {forward_lean}`ZMod n`-torsor can be reindexed along
$`i \mapsto i +_v i_0` to {forward_lean}`Finset.range n`
({forward}`TauCeti.prod_eq_prod_range_zmod_vadd`, {forward}`TauCeti.sum_eq_sum_range_zmod_vadd`),
and on a finite torsor, a family with sum zero admits a cyclic antiderivative. Cutting the cycle at
$`i_0` in the clockwise direction yields {forward}`TauCeti.zmodTorsorClockwiseEquiv` applied to
$`i₀`, an equivalence $`\operatorname{Fin}(n) \simeq \iota` (Fin n ≃ ι).
-/

public section

namespace TauCeti

/-- A torsor under {lean}`ZMod n` is finite when $`n \ne 0`. -/
theorem finite_zmod_torsor (ι : Type*) {n : ℕ} [NeZero n] [AddTorsor (ZMod n) ι] :
    Finite ι := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  exact Finite.of_equiv (ZMod n) (Equiv.vaddConst i₀)

/-- A finite torsor under {lean}`ZMod n` has nonzero modulus. -/
theorem neZero_of_finite_zmod_torsor (n : ℕ) (ι : Type*) [AddTorsor (ZMod n) ι] [Finite ι] :
    NeZero n := ⟨by
  rintro rfl
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have := Finite.of_equiv ι (Equiv.vaddConst i₀).symm
  exact not_finite (ZMod 0)⟩

/-- A function on a {lean}`ZMod n`-torsor that is invariant under shifting by $`1` is constant. -/
theorem eq_of_forall_vadd_one_eq {n : ℕ} {ι α : Type*} [AddTorsor (ZMod n) ι]
    {f : ι → α} (hf : ∀ j : ι, f ((1 : ZMod n) +ᵥ j) = f j) (i₀ i₁ : ι) :
    f i₁ = f i₀ := by
  have hint (k : ℤ) : f ((k : ZMod n) +ᵥ i₀) = f i₀ := by
    induction k using Int.induction_on with
    | zero => rw [Int.cast_zero, zero_vadd]
    | succ k ih => rw [Int.cast_add, Int.cast_one, add_comm, ← vadd_vadd, hf, ih]
    | pred k ih => rw [← ih, ← hf, vadd_vadd, Int.cast_sub, Int.cast_one, add_sub_cancel]
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (i₁ -ᵥ i₀)
  rw [← vsub_vadd i₁ i₀, ← hk, hint]

/-- *Multiplying around a cycle from a base point.* For $`n > 0`, the product of {lean}`f` over a
torsor {lean}`ι` under {lean}`ZMod n` is its product along $`i \mapsto i +_v i_0` over
{lean}`Finset.range n`, for any base point {lean}`i₀`. For {forward_lean}`ι = ZMod n` this reads
{lean}`∀ (f : ZMod n → M) (i₀ : ZMod n), ∏ j, f j = ∏ i ∈ Finset.range n, f (i + i₀)`. -/
@[to_additive /-- *Summing around a cycle from a base point.* For $`n > 0`, the sum of {lean}`f`
over a torsor {lean}`ι` under {lean}`ZMod n` is its sum along $`i \mapsto i +_v i_0` over
{lean}`Finset.range n`, for any base point {lean}`i₀`. For {forward_lean}`ι = ZMod n` this reads
{lean}`∀ {M : Type} [AddCommMonoid M] (f : ZMod n → M) (i₀ : ZMod n), ∑ j, f j = ∑ i ∈ Finset.range n, f (i + i₀)`.
-/]
theorem prod_eq_prod_range_zmod_vadd {n : ℕ} {ι M : Type*} [CommMonoid M] [NeZero n]
    [AddTorsor (ZMod n) ι] [Fintype ι] (f : ι → M) (i₀ : ι) :
    ∏ j : ι, f j = ∏ i ∈ Finset.range n, f ((i : ZMod n) +ᵥ i₀) := by
  rw [← (Equiv.vaddConst i₀).prod_comp, ← ZMod.prod_val_eq_prod_range]
  simp only [Equiv.coe_vaddConst, ZMod.natCast_zmod_val]

/-- Given a family $`g : \iota \to M` on a finite {lean}`ZMod n`-torsor with {lean}`∑ j, g j = 0`,
there is a cyclic antiderivative $`z : \iota \to M` satisfying
$`z((1 : \operatorname{ZMod}(n)) +_v j) = z(j) + g(j)` for every $`j`. -/
theorem exists_forall_vadd_one_eq_add {n : ℕ} {ι M : Type*} [AddCommMonoid M]
    [AddTorsor (ZMod n) ι] [Fintype ι] {g : ι → M} (hg : ∑ j : ι, g j = 0) :
    ∃ z : ι → M, ∀ j : ι, z ((1 : ZMod n) +ᵥ j) = z j + g j := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have := neZero_of_finite_zmod_torsor n ι
  let z : ι → M := fun j ↦ ∑ k ∈ Finset.range (j -ᵥ i₀).val, g ((k : ZMod n) +ᵥ i₀)
  refine ⟨z, fun j ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : ZMod n, x +ᵥ i₀ = j := ⟨j -ᵥ i₀, vsub_vadd j i₀⟩
  have hval : ((1 : ZMod n) + x).val = (x.val + 1) % n := by
    rw [← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val, add_comm]
  have hstep : ∑ k ∈ Finset.range (x.val + 1), g ((k : ZMod n) +ᵥ i₀) =
      (∑ k ∈ Finset.range x.val, g ((k : ZMod n) +ᵥ i₀)) + g (x +ᵥ i₀) := by
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
  simp only [z, vadd_vadd, vadd_vsub, hval]
  rcases Nat.lt_or_ge (x.val + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, hstep]
  · have heq : x.val + 1 = n := le_antisymm x.val_lt hge
    rw [← hstep, heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty,
      ← sum_eq_sum_range_zmod_vadd g i₀, hg]

/-- The clockwise enumeration {lean}`fun p : Fin n => -(p : ZMod n) +ᵥ i₀` of a
{lean}`ZMod n`-torsor cut at {lean}`i₀`. -/
def zmodTorsorClockwiseEquiv {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι] (i₀ : ι) :
    Fin n ≃ ι :=
  ((ZMod.finEquiv n).toEquiv.trans (Equiv.neg (ZMod n))).trans (Equiv.vaddConst i₀)

/-- Evaluating {lean}`zmodTorsorClockwiseEquiv i₀` at {lean}`p : Fin n` gives
{lean}`-(p : ZMod n) +ᵥ i₀`. -/
@[simp]
theorem zmodTorsorClockwiseEquiv_apply {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι]
    (i₀ : ι) (p : Fin n) :
    zmodTorsorClockwiseEquiv i₀ p = -((p : ℕ) : ZMod n) +ᵥ i₀ := by
  simp [zmodTorsorClockwiseEquiv]

/-- The inverse of {lean}`zmodTorsorClockwiseEquiv i₀` sends $`j : \iota` to the canonical
{lean}`Fin n` representative of {lean}`-(j -ᵥ i₀)`. -/
@[simp]
theorem zmodTorsorClockwiseEquiv_symm_apply {n : ℕ} [NeZero n] {ι : Type*} [AddTorsor (ZMod n) ι]
    (i₀ j : ι) :
    (zmodTorsorClockwiseEquiv i₀).symm j = (ZMod.finEquiv n).symm (-(j -ᵥ i₀)) := by
  simp [zmodTorsorClockwiseEquiv]

end TauCeti
