/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Root.KostantStability
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral divided root-string coefficients

For a Chevalley system $`x`, the coefficient of $`x \gamma` in $`(ad (x \alpha))^n (x \beta) / n!`,
where $`\gamma = \beta + n \alpha`, is an integer. These are the coefficients usually denoted
$`M_{\alpha,\beta,n}` in the Chevalley commutator formula. Keeping the coefficient in $`\mathbb{Z}`
permits reduction in characteristics dividing $`n!`; division in the value field would lose
precisely that information.

This file defines
{forward (full := TauCeti.IsChevalleySystem.intDividedStructureConstant)}`IsChevalleySystem.intDividedStructureConstant`,
characterizes it by its action on root vectors, and proves the recurrence
$`(n + 1) M_{\alpha,\beta,n+1} = M_{\alpha,\beta,n} N_{\alpha,\beta+n\alpha}`. The finite-string
product theorem identifies $`n! M_{\alpha,\beta,n}` with the product of its successive bracket
coefficients. Degree zero gives $`1`, and degree one recovers
{name (full := TauCeti.IsChevalleySystem.intStructureConstant)}`IsChevalleySystem.intStructureConstant`.
The source roots are nonopposite; the exceptional string through $`-\alpha`, which passes through
the Cartan subalgebra, is not part of this interface.

The construction uses the rising-factorial computation
{name (full := TauCeti.IsChevalleySystem.ad_pow_rootVector_eq_zero_or_exists)}`IsChevalleySystem.ad_pow_rootVector_eq_zero_or_exists`
from {module}`TauCeti.Algebra.Lie.Weights.Root.KostantStability`, rather than a new proof of
factorial cancellation. The defining bracket equation always holds. When the target weight $`\gamma`
is nonzero, so that its root vector $`x \gamma` is nonzero, uniqueness makes the resulting integer
independent of the existence witness used in the definition; when $`x \gamma` vanishes the integer
is unspecified.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §25.5.
* R. W. Carter, _Simple Groups of Lie Type_, §4.4 and Theorem 5.2.2.
-/

public section

namespace TauCeti.IsChevalleySystem

open LieAlgebra LieAlgebra.IsKilling LieModule

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
  (α β : Weight K H L) (hβ : β.IsNonZero) (hab : (α : H → K) + β ≠ 0)

/-- The integer coefficient $`M_{\alpha,\beta,n}` of the divided iterated bracket at
$`\gamma = \beta + n \alpha`, for nonopposite source weights. The bracket equation
$`(ad (x \alpha))^n (x \beta) / n! = M_{\alpha,\beta,n} \cdot x \gamma` always holds
({forward}`inv_factorial_smul_ad_pow_eq_intDividedStructureConstant_zsmul`). It determines the
coefficient when {lean}`γ` is nonzero, so that {lean}`x γ ≠ 0`
({forward}`eq_intDividedStructureConstant_iff`); when {lean}`x γ` vanishes the coefficient is
unspecified. -/
noncomputable def intDividedStructureConstant
    (γ : Weight K H L) (n : ℕ) (hγ : (γ : H → K) = (β : H → K) + (n : K) • (α : H → K)) : ℤ :=
  Classical.choose (hx.exists_int_inv_factorial_smul_ad_pow_eq_zsmul α β hab γ n hγ)

/-- The divided iterated bracket is the integer coefficient times its root vector. -/
theorem inv_factorial_smul_ad_pow_eq_intDividedStructureConstant_zsmul
    (γ : Weight K H L) (n : ℕ) (hγ : (γ : H → K) = (β : H → K) + (n : K) • (α : H → K)) :
    (n.factorial : K)⁻¹ • ((ad K L (x α)) ^ n) (x β) =
      hx.intDividedStructureConstant α β hab γ n hγ • x γ :=
  Classical.choose_spec (hx.exists_int_inv_factorial_smul_ad_pow_eq_zsmul α β hab γ n hγ)

/-- For a nonzero target weight {lean}`γ`, the coefficient is uniquely determined by the divided
iterated bracket equation. -/
theorem eq_intDividedStructureConstant_iff
    (γ : Weight K H L) (n : ℕ) (hγ : (γ : H → K) = (β : H → K) + (n : K) • (α : H → K))
    (hγnz : γ.IsNonZero) (z : ℤ) :
    z = hx.intDividedStructureConstant α β hab γ n hγ ↔
      (n.factorial : K)⁻¹ • ((ad K L (x α)) ^ n) (x β) = z • x γ := by
  rw [hx.inv_factorial_smul_ad_pow_eq_intDividedStructureConstant_zsmul α β hab γ n hγ]
  constructor
  · rintro rfl
    rfl
  · intro hz
    apply Int.cast_injective (α := K)
    apply smul_left_injective K (hx.toIsSl2System.ne_zero γ hγnz)
    simpa only [Int.cast_smul_eq_zsmul] using hz.symm

include hβ in
/-- Degree zero has coefficient one. -/
theorem intDividedStructureConstant_zero :
    hx.intDividedStructureConstant α β hab β 0 (by simp) = 1 := by
  symm
  apply (hx.eq_intDividedStructureConstant_iff α β hab β 0 _ hβ 1).2
  simp

/-- Degree one recovers the ordinary integer structure constant. -/
theorem intDividedStructureConstant_one
    (γ : Weight K H L) (hγ : (γ : H → K) = (α : H → K) + β) (hγnz : γ.IsNonZero) :
    hx.intDividedStructureConstant α β hab γ 1 (by simpa [add_comm] using hγ) =
      hx.intStructureConstant α β γ hγnz hγ := by
  symm
  apply (hx.eq_intDividedStructureConstant_iff α β hab γ 1 _ hγnz _).2
  simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, ad_apply] using
    hx.lie_eq_intStructureConstant_zsmul α β γ hγnz hγ

/-- Consecutive divided root-string coefficients satisfy
$`(n + 1) M_{\alpha,\beta,n+1} = M_{\alpha,\beta,n} N_{\alpha,\gamma}`, with
$`\gamma = \beta + n \alpha`. This equation takes place in $`\mathbb{Z}`, before any reduction of
the coefficients. -/
theorem succ_mul_intDividedStructureConstant
    (γ δ : Weight K H L) (n : ℕ)
    (hγ : (γ : H → K) = (β : H → K) + (n : K) • (α : H → K))
    (hδ : (δ : H → K) = (β : H → K) + ((n + 1 : ℕ) : K) • (α : H → K)) (hδnz : δ.IsNonZero) :
    (n + 1 : ℤ) * hx.intDividedStructureConstant α β hab δ (n + 1) hδ =
      hx.intDividedStructureConstant α β hab γ n hγ *
        hx.intStructureConstant α γ δ hδnz
          (δ.coe_eq_add_of_coe_eq_add_natCast_smul_succ hγ hδ) := by
  have hstep := δ.coe_eq_add_of_coe_eq_add_natCast_smul_succ hγ hδ
  have hpow : ((ad K L (x α)) ^ (n + 1)) (x β) =
      ⁅x α, ((ad K L (x α)) ^ n) (x β)⁆ := by
    simp [pow_succ', mul_apply_eq_comp, ad_apply]
  apply Int.cast_injective (α := K)
  apply smul_left_injective K (hx.toIsSl2System.ne_zero δ hδnz)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_smul,
    Int.cast_smul_eq_zsmul]
  rw [← hx.inv_factorial_smul_ad_pow_eq_intDividedStructureConstant_zsmul
      α β hab δ (n + 1) hδ,
    ← hx.lie_eq_intStructureConstant_zsmul α γ δ hδnz hstep, ← lie_zsmul,
    ← hx.inv_factorial_smul_ad_pow_eq_intDividedStructureConstant_zsmul α β hab γ n hγ]
  simp only [hpow, lie_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

include hβ in
/-- Along a finite root string, the product of the successive integral bracket
coefficients is $`n!` times the divided coefficient. Only the portion $`0, \ldots, n` of
{lean}`γ` is required to be a root string. In particular, this does not assert the
existence of an infinite string of roots. -/
theorem factorial_mul_intDividedStructureConstant_eq_prod
    (γ : ℕ → Weight K H L) (N : ℕ → ℤ) (n : ℕ)
    (hγ : ∀ k ≤ n, (γ k : H → K) = (β : H → K) + (k : K) • (α : H → K))
    (hN : ∀ k < n, ⁅x α, x (γ k)⁆ = N k • x (γ (k + 1))) :
    (n.factorial : ℤ) * hx.intDividedStructureConstant α β hab (γ n) n (hγ n le_rfl) =
      ∏ k ∈ Finset.range n, N k := by
  induction n with
  | zero =>
    have hzero : γ 0 = β := DFunLike.coe_injective (by simpa using hγ 0 le_rfl)
    subst_vars
    simpa using hx.intDividedStructureConstant_zero α (γ 0) hβ hab
  | succ n ih =>
    have hγn := hγ n (by omega)
    have hγs := hγ (n + 1) le_rfl
    have hnz : (γ (n + 1)).IsNonZero := by
      by_cases hα : α.IsZero
      · -- for `α = 0` the string stays at `β`
        refine fun h ↦ hβ ?_
        have h1 := h.eq
        rwa [hγs, hα.eq, smul_zero, add_zero] at h1
      · exact (γ (n + 1)).isNonZero_of_coe_eq_add_natCast_smul hα hβ hab hγs
    have hstep := (γ (n + 1)).coe_eq_add_of_coe_eq_add_natCast_smul_succ hγn hγs
    have hconst := (hx.eq_intStructureConstant_iff α (γ n) (γ (n + 1)) hnz hstep (N n)).2
      (hN n (by omega))
    have hrec := hx.succ_mul_intDividedStructureConstant α β hab
      (γ n) (γ (n + 1)) n hγn hγs hnz
    rw [← hconst] at hrec
    have hprod := ih (fun k hk => hγ k (by omega)) (fun k hk => hN k (by omega))
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    linear_combination (n.factorial : ℤ) * hrec + N n * hprod

end TauCeti.IsChevalleySystem
