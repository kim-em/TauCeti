/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrange resolvents of a field automorphism

When $`\sigma^n = 1` and $`\eta^n = 1` with $`n > 0`, the Lagrange resolvent
$`(\eta, y) = \sum_{k < n} \eta^k \sigma^k(y)` lies in the $`\eta^{-1}`-eigenspace of $`\sigma`. If
the base field contains a primitive $`n`-th root of unity,
{forward}`IsPrimitiveRoot.sum_inv_pow_mul_lagrangeResolvent` recovers every term of the orbit
segment from the resolvents. This inversion does not require $`\sigma^n = 1`.

For a generator of a cyclic Galois group of order $`n` and a primitive $`n`-th root $`\zeta` in the
base field, Dedekind independence gives a nonzero $`(\zeta, y)`. Every such resolvent generates the
extension and has its $`n`-th power in the base field. This gives explicit radical generators
for cyclic extensions.

## References

* J.-P. Escofier, _Galois Theory_, §§10.5–10.6, pp. 182–184.
* J. S. Milne, _Fields and Galois Theory_, v5.10, Proposition 5.27. The stabilizer argument
  parallels the eigenvector step in Mathlib's
  {name (scope := "Mathlib.FieldTheory.KummerExtension")}`exists_root_adjoin_eq_top_of_isCyclic`.
* See also lean-POLY, [POLY/Galois/Kummer.lean][POLY-Kummer] (commit ee86ee8), for the
  function form of the resolvent and inversion at index zero.

[POLY-Kummer]: https://github.com/bjbraams/lean-POLY/blob/ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd/POLY/Galois/Kummer.lean
-/

public noncomputable section

open Finset IntermediateField
open Polynomial (nthRootsFinset)

namespace AlgEquiv

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The Lagrange resolvent of length {lean}`n` with weight {lean}`η`, linear in the element being
resolved. -/
def lagrangeResolvent (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) : A →ₗ[R] A :=
  ∑ k ∈ range n, η ^ k • (σ ^ k).toLinearMap

/-- As a linear map, the resolvent is a linear combination of powers of the automorphism. -/
theorem lagrangeResolvent_def (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) :
    σ.lagrangeResolvent n η = ∑ k ∈ range n, η ^ k • (σ ^ k).toLinearMap :=
  (rfl)

/-- Evaluation of the resolvent as a weighted sum of iterates. -/
theorem lagrangeResolvent_apply (σ : A ≃ₐ[R] A) (n : ℕ) (η : R) (y : A) :
    σ.lagrangeResolvent n η y = ∑ k ∈ range n, algebraMap R A (η ^ k) * (σ ^ k) y := by
  rw [lagrangeResolvent_def, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, toLinearMap_apply, Algebra.smul_def]

/-- The empty resolvent is the zero map. -/
@[simp]
theorem lagrangeResolvent_zero_length (σ : A ≃ₐ[R] A) (η : R) : σ.lagrangeResolvent 0 η = 0 := by
  simp [lagrangeResolvent_def]

/-- If both the automorphism and the weight have {lean}`n`-th power one, applying the automorphism
to a resolvent and multiplying by the weight recovers the resolvent. -/
theorem lagrangeResolvent_apply_mul {σ : A ≃ₐ[R] A} {n : ℕ} (hσ : σ ^ n = 1)
    {η : R} (hη : η ^ n = 1) (y : A) :
    algebraMap R A η * σ (σ.lagrangeResolvent n η y) = σ.lagrangeResolvent n η y := by
  have shift (k : ℕ) :
      algebraMap R A η * σ (algebraMap R A (η ^ k) * (σ ^ k) y) =
        algebraMap R A (η ^ (k + 1)) * (σ ^ (k + 1)) y := by
    simp only [map_mul, commutes, pow_succ', mul_apply, mul_assoc]
  rw [lagrangeResolvent_apply]
  exact map_sum_range_eq_self_of_periodic (p := n)
    ((AddMonoidHom.mulLeft (algebraMap R A η)).comp σ.toLinearMap.toAddMonoidHom)
    (fun k ↦ algebraMap R A (η ^ k) * (σ ^ k) y) (by simp [hσ, hη]) fun k ↦ (shift k).symm

end Algebra

/-- Dedekind independence ensures that for any weight some resolvent of length {lean}`orderOf σ`
is nonzero when {lean}`σ` has finite order. -/
theorem exists_lagrangeResolvent_ne_zero {R A : Type*} [CommSemiring R] [CommRing A]
    [IsDomain A] [Algebra R A] {σ : A ≃ₐ[R] A} (hσ : 0 < orderOf σ) (η : R) :
    ∃ y : A, σ.lagrangeResolvent (orderOf σ) η y ≠ 0 := by
  by_contra! h
  -- As in Mathlib's `minpoly_algEquiv_toLinearMap`, restrict Dedekind independence
  -- to the distinct powers of σ. Work over A so the scalar map need not be injective.
  have hli := ((linearIndependent_algHom_toLinearMap R A A).comp _
    AlgEquiv.coe_toAlgHom_injective).comp _
      (Subtype.val_injective.comp (finEquivPowers (orderOf_pos_iff.mp hσ)).injective)
  have h0 := Fintype.linearIndependent_iff.mp hli
    (fun k ↦ algebraMap R A (η ^ (k : ℕ))) (LinearMap.ext fun y ↦ by
      have hy := h y
      rw [lagrangeResolvent_apply, ← Fin.sum_univ_eq_sum_range
        (fun k ↦ algebraMap R A (η ^ k) * (σ ^ k) y)] at hy
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply,
        finEquivPowers_apply, AlgHom.toLinearMap_apply, toAlgHom_apply, smul_eq_mul,
        LinearMap.zero_apply] using hy) ⟨0, hσ⟩
  simp at h0

/-- Inversion of the Lagrange resolvents at index {lean}`r`. At $`r = 0` their sum is $`n \cdot y`.
-/
theorem _root_.IsPrimitiveRoot.sum_inv_pow_mul_lagrangeResolvent {F E : Type*}
    [Field F] [Semiring E] [Algebra F E] {n : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (σ : E ≃ₐ[F] E) (y : E) {r : ℕ} (hr : r < n) :
    ∑ η ∈ nthRootsFinset n (1 : F), algebraMap F E (η⁻¹ ^ r) * σ.lagrangeResolvent n η y =
      (n : E) * (σ ^ r) y := by
  simp_rw [lagrangeResolvent_apply, mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm, sum_eq_single_of_mem r (mem_range.mpr hr)]
  · rw [← sum_mul, ← map_sum, hζ.sum_nthRootsFinset_inv_pow_mul_pow_eq hr hr]
    simp
  · intro k hk hkr
    rw [← sum_mul, ← map_sum, hζ.sum_nthRootsFinset_inv_pow_mul_pow_eq hr (mem_range.mp hk)]
    simp [hkr]

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] {σ : E ≃ₐ[F] E}

/-- For a generator {lean}`σ` of the Galois group and a common period {lean}`n` of {lean}`σ` and
{lean}`η`, both the {lean}`n`-th power of the resolvent and its product with the inverse-weight
resolvent lie in the base field. -/
theorem lagrangeResolvent_pow_mem_range_and_mul_mem_range (hgen : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {n : ℕ} (hσ : σ ^ n = 1) {η : F} (hη : η ^ n = 1) (y : E) :
    σ.lagrangeResolvent n η y ^ n ∈ (algebraMap F E).range ∧
      σ.lagrangeResolvent n η y * σ.lagrangeResolvent n η⁻¹ y ∈ (algebraMap F E).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have fixed (x : E) (hx : σ x = x) : x ∈ (algebraMap F E).range := by
    have hx' := (mem_fixedField_zpowers_iff σ x).mpr hx
    rw [(Subgroup.eq_top_iff' _).mpr hgen, InfiniteGalois.fixedField_bot, mem_bot] at hx'
    exact hx'
  have h := lagrangeResolvent_apply_mul hσ hη y
  refine ⟨fixed _ ?_, fixed _ ?_⟩
  · simpa only [mul_pow, ← map_pow, hη, map_one, one_mul] using congrArg (· ^ n) h
  · have hi := lagrangeResolvent_apply_mul hσ (show η⁻¹ ^ n = 1 by simp [inv_pow, hη]) y
    have hu := (IsUnit.of_pow_eq_one hη hn).map (algebraMap F E)
    rw [map_inv₀] at hi
    simpa only [mul_mul_mul_comm (algebraMap F E η), mul_inv_cancel₀ hu.ne_zero, one_mul,
      map_mul] using congrArg₂ (· * ·) h hi

/-- Every nonzero resolvent at a primitive root of order {lean}`orderOf σ` generates the cyclic
Galois extension, and its power of that order belongs to the base field. -/
theorem adjoin_lagrangeResolvent_eq_top (hgen : ∀ τ, τ ∈ Subgroup.zpowers σ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (orderOf σ)) {y : E}
    (hy : σ.lagrangeResolvent (orderOf σ) ζ y ≠ 0) :
    F⟮σ.lagrangeResolvent (orderOf σ) ζ y⟯ = ⊤ ∧
      σ.lagrangeResolvent (orderOf σ) ζ y ^ orderOf σ ∈ (algebraMap F E).range := by
  refine ⟨?_, (lagrangeResolvent_pow_mem_range_and_mul_mem_range hgen
    (pow_orderOf_eq_one σ) hζ.pow_eq_one y).1⟩
  have hn : orderOf σ ≠ 0 := fun h ↦ hy (by simp [h])
  have heig := lagrangeResolvent_apply_mul (pow_orderOf_eq_one σ) hζ.pow_eq_one y
  rw [← eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr (hζ.ne_zero hn)), ← map_inv₀,
    mul_comm] at heig
  -- A power fixing the nonzero resolvent has eigenvalue one, so its exponent is a multiple
  -- of the order of σ.
  rw [← fixingSubgroup_eq_bot_iff, fixingSubgroup_adjoin_simple, eq_bot_iff]
  intro τ hτ
  obtain ⟨k, rfl⟩ := (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hn)).mem_powers_iff_mem_zpowers.mpr
    (hgen τ)
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hτ
  rw [σ.pow_apply_eq_mul_pow (σ.commutes ζ⁻¹) heig, mul_eq_left₀ hy] at hτ
  rw [← map_pow, map_eq_one_iff _ (algebraMap F E).injective] at hτ
  exact Subgroup.mem_bot.mpr (orderOf_dvd_iff_pow_eq_one.mp (hζ.inv.dvd_of_pow_eq_one k hτ))

end AlgEquiv
