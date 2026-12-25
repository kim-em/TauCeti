/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.LevelOneCosets
import scripts.DocRoles

set_option doc.verso true

/-!
# The single double coset
$`\operatorname{SL}(2, \mathbb{Z}) \operatorname{diag}(1, n) \operatorname{SL}(2, \mathbb{Z})`

At level one the Hecke operator $`T_n` on $`S_k(\operatorname{SL}(2, \mathbb{Z}))`
({name}`TauCeti.heckeTCuspLevelOne`) is the slash sum over all integral matrices of determinant $`n`
modulo $`\operatorname{SL}(2, \mathbb{Z})`, represented by the upper-triangular matrices of
{forward_lean}`FixedDetMatrices.reps n`. The operator {name}`HeckeRing.GL2.heckeTCuspNat` of level
$`\Gamma_1(1) = \operatorname{SL}(2, \mathbb{Z})` is the slash sum over the single double coset
$`\operatorname{SL}(2, \mathbb{Z}) \operatorname{diag}(1, n) \operatorname{SL}(2, \mathbb{Z})`. That
double coset consists of the primitive matrices of determinant $`n`, so its right cosets are
represented by {forward_lean}`FixedDetMatrices.primitiveReps n`
({name}`HeckeRing.GL2.doubleCoset_natDiagGL_Gamma1_one_eq_iUnion`).

Write $`T(1, n)` for the single-coset operator. When $`n` is squarefree every integral matrix of
determinant $`n` is primitive ({name}`TauCeti.heckeSlashLevelOne_of_squarefree`), so
$`T_n = T(1, n)`. At $`n = p^2` the only imprimitive representative is the scalar matrix $`p`, which
slashes by $`p^{k-2}` ({name}`TauCeti.heckeSlashLevelOne_prime_sq`), so
$`T_{p^2} = T(1, p^2) + p^{k-2}`. Taking traces,
$`tr T(1, p^2) = tr T_{p^2} - p^{k-2} \dim S_k(\operatorname{SL}(2, \mathbb{Z}))`.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_diagCosetGamma1_one`: the single-coset slash sum of a
  level-one form is its slash sum over $`\operatorname{primitiveReps}(n)`, and
  {forward}`TauCeti.coe_conj_heckeTCuspNat_one`: so is $`T(1, n)` carried to
  $`S_k(\operatorname{SL}(2, \mathbb{Z}))`.
* {forward}`TauCeti.heckeTCuspLevelOne_of_squarefree`: $`T_n = T(1, n)` on
  $`S_k(\operatorname{SL}(2, \mathbb{Z}))` for squarefree $`n`.
* {forward}`TauCeti.heckeTCuspLevelOne_prime_sq`: $`T_{p^2} = T(1, p^2) + p^{k-2}` on
  $`S_k(\operatorname{SL}(2, \mathbb{Z}))`.
* {forward}`TauCeti.trace_heckeTCuspNat_one_prime_sq`: the trace of $`T(1, p^2)`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.3: Proposition 3.32, the description of a double coset by its elementary divisors,
  which at level one makes
  $`\operatorname{SL}(2, \mathbb{Z}) \operatorname{diag}(1, n) \operatorname{SL}(2, \mathbb{Z})` the
  set of primitive integral matrices of determinant $`n`.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.5: the double cosets $`T(l, m)` of
  $`\operatorname{diag}(l, m)` and the Hecke operator $`T(n)`, the sum of the $`T(l, m)` over
  $`lm = n` with $`l \mid m`, in which the scalar double cosets $`T(l, l)` act by scalars.
-/

public section

open Matrix UpperHalfPlane CongruenceSubgroup DoubleCoset FixedDetMatrices HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (n : ℕ) [NeZero n]

variable (k : ℤ) {F : Type*} [FunLike F ℍ ℂ]
  [SlashInvariantFormClass F ((Gamma1 1).map (mapGL ℝ)) k]

/-- *The single-coset slash sum of a level-one form is its slash sum over the primitive
representatives of determinant {lean}`n`.* -/
theorem heckeSlashSum_diagCosetGamma1_one (f : F) :
    heckeSlashSum k (diagCosetGamma1 1 n) ⇑f =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  rw [← Finset.sum_coe_sort]
  exact heckeSlashSum_coe_eq_sum_of_rightCosets k (diagCosetGamma1 1 n) _
    (by rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
      doubleCoset_natDiagGL_Gamma1_one_eq_iUnion]) (op_toGL_smul_Gamma1_one_injective n) f

end HeckeRing.GL2

namespace TauCeti

open HeckeRing.GL2

variable (k : ℤ)

/-- *The single-coset operator of level $`\Gamma_1(1)`, carried to
$`S_k(\operatorname{SL}(2, \mathbb{Z}))`*: under {name}`cuspFormGamma1OneEquiv`,
$`\operatorname{heckeTCuspNat}(k, n)` is the slash sum over the primitive representatives of
determinant {lean}`n`. -/
theorem coe_conj_heckeTCuspNat_one (n : ℕ) [NeZero n] (f : CuspForm 𝒮ℒ k) :
    ⇑((cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) f) =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  have h := heckeSlashSum_diagCosetGamma1_one n k ((cuspFormGamma1OneEquiv k).symm f)
  rw [CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply] at h
  simp [LinearEquiv.conj_apply, h]

/-- *$`T_n = T(1, n)` on $`S_k(\operatorname{SL}(2, \mathbb{Z}))` for squarefree {lean}`n`*, where
$`T(1, n)` is the single-coset operator $`\operatorname{heckeTCuspNat}(k, n)` of level
$`\Gamma_1(1)`, carried to $`S_k(\operatorname{SL}(2, \mathbb{Z}))` by
{name}`cuspFormGamma1OneEquiv`. -/
theorem heckeTCuspLevelOne_of_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) :
    heckeTCuspLevelOne k n = (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, coe_conj_heckeTCuspNat_one, heckeSlashLevelOne_of_squarefree k n hn]

variable (p : ℕ) [Fact p.Prime]

/-- *$`T_{p^2} = T(1, p^2) + p^{k-2}` on $`S_k(\operatorname{SL}(2, \mathbb{Z}))`*, where
$`T(1, p^2)` is the single-coset operator $`\operatorname{heckeTCuspNat}(k, p^2)` of level
$`\Gamma_1(1)`, carried to $`S_k(\operatorname{SL}(2, \mathbb{Z}))` by
{name}`cuspFormGamma1OneEquiv`. The scalar matrix {lean}`p` is the only representative of
determinant $`p^2` outside the double coset of $`\operatorname{diag}(1, p^2)`. -/
theorem heckeTCuspLevelOne_prime_sq :
    heckeTCuspLevelOne k (p ^ 2) =
      (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k (p ^ 2)) +
        (p : ℂ) ^ (k - 2) • 1 := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, heckeSlashLevelOne_prime_sq, LinearMap.add_apply, FunLike.coe_add,
    coe_conj_heckeTCuspNat_one, LinearMap.smul_apply, one_apply_eq_self, FunLike.coe_smul]

/-- *The trace of the single-coset operator $`T(1, p^2)` at level one* is
$`tr T_{p^2} - p^{k-2} \dim S_k(\operatorname{SL}(2, \mathbb{Z}))`. -/
theorem trace_heckeTCuspNat_one_prime_sq :
    LinearMap.trace ℂ _ (heckeTCuspNat (N := 1) k (p ^ 2)) =
      LinearMap.trace ℂ _ (heckeTCuspLevelOne k (p ^ 2)) -
        (p : ℂ) ^ (k - 2) * Module.finrank ℂ (CuspForm 𝒮ℒ k) := by
  rw [heckeTCuspLevelOne_prime_sq, map_add, LinearMap.trace_conj', map_smul, LinearMap.trace_one,
    smul_eq_mul, add_sub_cancel_right]

/-- *The scalar-coset correction at `n = 4`, `k = 12` is `2¹⁰ = 1024`*: on `S₁₂(SL(2, ℤ))` the
composite `T₄` is the single-coset operator `T(1, 4)` plus `1024`. -/
example : heckeTCuspLevelOne 12 4 =
    (cuspFormGamma1OneEquiv 12).conj (heckeTCuspNat (N := 1) 12 4) + (1024 : ℂ) • 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := heckeTCuspLevelOne_prime_sq 12 2
  norm_num at h
  exact h

end TauCeti

end
