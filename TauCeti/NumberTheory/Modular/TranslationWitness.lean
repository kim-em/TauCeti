/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite image and diagonal translation witnesses for representations of
$`\operatorname{SL}_2(\mathbb{Z})`

For positive $`L`, {forward}`MonoidHom.finite_range_of_Gamma_le_ker` gives finite image when
$`\Gamma(L) \le \ker \rho`. Thus $`\rho(T)` has finite order, and for complex matrix representations
{forward}`MonoidHom.exists_inv_mul_mul_eq_diagonal_exp_of_Gamma_le_ker` gives a diagonal translation
witness with rational exponents.

## References

* K. Conrad, _SL(2, Z)_, Theorem 3.2 and Corollary 3.4.
-/

public section

open Complex Matrix Real CongruenceSubgroup

open scoped MatrixGroups

namespace MonoidHom

/-- *Kernel containment gives finite image.* If the principal congruence subgroup $`\Gamma(L)`, with
$`L \ge 1`, lies in the kernel of a homomorphism {lean}`ρ` from $`\operatorname{SL}_2(\mathbb{Z})`,
then {lean}`ρ` has finite image: the kernel of {lean}`ρ` has finite index, as $`\Gamma(L)` does. -/
theorem finite_range_of_Gamma_le_ker {M : Type*} [MulOneClass M] {L : ℕ} [NeZero L]
    (ρ : SL(2, ℤ) →* M) (h : Gamma L ≤ ρ.ker) : (Set.range ρ).Finite :=
  ρ.finite_range_of_le_ker h

/-- If {lean}`Γ(L) ≤ ker ρ` for a complex matrix representation {lean}`ρ` of
$`\operatorname{SL}_2(\mathbb{Z})` and some $`L \ge 1`, then for some $`N \ge 1` the translation
admits a diagonal witness $`E^{-1} \rho(T) E = \operatorname{diag}(\exp(2\pi i a_j / N))` with
natural numbers $`a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_of_Gamma_le_ker {ι : Type*} [Fintype ι]
    [DecidableEq ι] {L : ℕ} [NeZero L] (ρ : SL(2, ℤ) →* GL ι ℂ) (h : Gamma L ≤ ρ.ker) :
    ∃ N ≠ 0, ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * (E : Matrix ι ι ℂ) =
        diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  obtain ⟨N, hN, hpow⟩ := (ρ.isOfFinOrder_of_finite_range (ρ.finite_range_of_Gamma_le_ker h)
    ModularGroup.T).exists_pow_eq_one
  refine ⟨N, hN.ne', exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one hN.ne' ?_⟩
  rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]

end MonoidHom
