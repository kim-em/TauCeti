/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products and partial contractions of linear forms on multivariate polynomials

For a finite index type $`\iota`, an arbitrary variable type $`\sigma`, and a commutative semiring
$`R`, a family of $`R`-linear forms
$`l : \iota \to \operatorname{Dual}_R(\operatorname{MvPolynomial}(\sigma, R))` induces a
tensor-product linear form {forward}`MvPolynomial.blockTensorDual` $`l`, an element of
$`\operatorname{Dual}_R(\operatorname{MvPolynomial}(\iota \times \sigma, R))`, on polynomials in
$`\iota`-indexed blocks of $`\sigma`-variables, constructed by pulling back
{name}`PiTensorProduct.dualDistrib` along the algebra homomorphism
$`R[X_{\iota \times \sigma}] \to \bigotimes_\iota R[X_\sigma]`.

For a chosen block $`j : \iota`, the $`R`-linear partial contraction
{forward}`MvPolynomial.blockTensorDualExcept` $`l\ j`, an $`R`-linear map
$`\operatorname{MvPolynomial}(\iota \times \sigma, R) \to \operatorname{MvPolynomial}(\sigma, R)`,
applies
$`l(i)` in every block $`i \ne j` and leaves a polynomial in block $`j`. Composing with a further
linear form $`m` in block $`j` recovers
{forward}`MvPolynomial.blockTensorDual` applied to $`\operatorname{Function.update}(l, j, m)`
({forward}`MvPolynomial.dual_apply_blockTensorDualExcept`), non-divisibility of a coefficient lifts
to a contributing monomial in $`f`
({forward}`MvPolynomial.exists_of_not_dvd_coeff_blockTensorDualExcept`), and total-degree bounds in
block $`j` are preserved ({forward}`MvPolynomial.blockTensorDualExcept_mem_restrictTotalDegree`).

## Main definitions and results

* {forward}`MvPolynomial.blockTensorDual`: tensor product of linear forms
  $`l : \iota \to \operatorname{Dual}_R(\operatorname{MvPolynomial}(\sigma, R))` acting on
  $`\operatorname{MvPolynomial}(\iota \times \sigma, R)`.
* {forward}`MvPolynomial.blockTensorDual_prod_rename`,
  {forward}`MvPolynomial.blockTensorDual_monomial`, {forward}`MvPolynomial.blockTensorDual_eq_sum`,
  {forward}`MvPolynomial.blockTensorDual_smul_aeval`: evaluation of
  {forward (full := MvPolynomial.blockTensorDual)}`blockTensorDual` on block products, monomials,
  arbitrary polynomials, and scaled point evaluations.
* {forward}`MvPolynomial.blockTensorDualExcept`: the $`R`-linear partial contraction applying
  $`l(i)` for all $`i \ne j`, with {forward}`MvPolynomial.blockTensorDualExcept_eq_sum`,
  {forward}`MvPolynomial.blockTensorDualExcept_monomial`,
  {forward}`MvPolynomial.blockTensorDualExcept_prod_rename`,
  {forward}`MvPolynomial.dual_apply_blockTensorDualExcept`,
  {forward}`MvPolynomial.exists_of_not_dvd_coeff_blockTensorDualExcept`, and
  {forward}`MvPolynomial.blockTensorDualExcept_mem_restrictTotalDegree`.

## References

* Adapted from {lit}`section TensorDual` in
  grh/src/New/UpperBound/ElementaryDivisors/AveragingMap.lean of grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
  Anthropic PBC).

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

noncomputable section

open Finset Function Module PiTensorProduct

namespace MvPolynomial

/-! ### Tensor products of linear forms -/

section BlockTensorDual

variable {ι σ R : Type*} [CommSemiring R]

/-- The tensor product of linear forms {lean}`l : ι → Dual R (MvPolynomial σ R)` on polynomials in
{lean}`ι`-indexed blocks of {lean}`σ`-variables, obtained by pulling back
{name}`PiTensorProduct.dualDistrib` along the algebra homomorphism
{lean}`MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R`. -/
def blockTensorDual [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) :
    Dual R (MvPolynomial (ι × σ) R) :=
  open scoped Classical in
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials $`f(j)`, one in each block $`j : \iota`, the tensor product of the
forms $`l(j)` is the product of the values $`l(j)(f(j))`. -/
theorem blockTensorDual_prod_rename [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : ι → MvPolynomial σ R) :
    blockTensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  classical
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [blockTensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On a monomial {lean}`monomial ν c`, {lean}`blockTensorDual l` evaluates to {lean}`c` times the
product over $`j : \iota` of $`l(j)` applied to the
monomial with exponent $`\nu.\operatorname{curry}(j)` and coefficient $`1`. -/
@[simp]
theorem blockTensorDual_monomial [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (ν : ι × σ →₀ ℕ) (c : R) :
    blockTensorDual l (monomial ν c) = c * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  rw [← smul_monomial_one, map_smul, smul_eq_mul, monomial_eq_prod_rename_curry,
    blockTensorDual_prod_rename]

/-- Expansion of {lean}`blockTensorDual l f` as a sum over {lean}`f.support`. -/
theorem blockTensorDual_eq_sum [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    blockTensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [f.linearMap_apply_eq_sum_coeff_smul (blockTensorDual l), smul_eq_mul,
    blockTensorDual_monomial, one_mul]

/-- On blockwise scaled evaluations $`j \mapsto z(j) \cdot \operatorname{aeval}(x(j))`,
{name}`blockTensorDual` evaluates to {lean}`(∏ j, z j) * eval (fun v ↦ x v.1 v.2) f`. -/
theorem blockTensorDual_smul_aeval [Fintype ι] (z : ι → R) (x : ι → σ → R)
    (f : MvPolynomial (ι × σ) R) :
    blockTensorDual (fun j : ι ↦ z j • (aeval (x j)).toLinearMap) f =
      (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) f := by
  rw [blockTensorDual_eq_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have heval_mon : eval (fun v : ι × σ ↦ x v.1 v.2) (monomial ν (f.coeff ν)) =
      f.coeff ν * ∏ j : ι, eval (x j) (monomial (ν.curry j) 1) := by
    rw [← smul_monomial_one, smul_eq_C_mul, map_mul, eval_C, monomial_eq_prod_rename_curry ν,
      map_prod]
    simp [eval_rename, Function.comp_def]
  simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, ← AlgHom.coe_toRingHom,
    coe_aeval_eq_eval, smul_eq_mul, Finset.prod_mul_distrib, heval_mon]
  ring

/-! ### Partial contraction in all blocks except one -/

/-- The {lean}`R`-linear map applying the forms $`l(i)` in all blocks $`i \ne j` of variables and
leaving a polynomial in block {lean}`j`. -/
def blockTensorDualExcept [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) (j : ι) :
    MvPolynomial (ι × σ) R →ₗ[R] MvPolynomial σ R :=
  open scoped Classical in
  haveI := Fintype.ofFinite ι
  (basisMonomials (ι × σ) R).constr R fun ν : ι × σ →₀ ℕ ↦
    (∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Value of {lean}`blockTensorDualExcept l j` on a monomial {lean}`monomial ν c`. -/
@[simp]
theorem blockTensorDualExcept_monomial [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (ν : ι × σ →₀ ℕ) (c : R) :
    blockTensorDualExcept l j (monomial ν c) =
      (c * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  rw [← smul_monomial_one, map_smul, blockTensorDualExcept,
    ← congrFun (coe_basisMonomials (ι × σ) R) ν, Module.Basis.constr_basis, smul_smul]
  -- Reconcile the `Classical` / `Fintype.ofFinite` instances in `blockTensorDualExcept` with the
  -- caller's `Fintype` / `DecidableEq` instances on `Finset.univ.erase j`.
  congr 2
  exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Explicit sum formula for {lean}`blockTensorDualExcept l j f`. -/
theorem blockTensorDualExcept_eq_sum [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : MvPolynomial (ι × σ) R) :
    blockTensorDualExcept l j f = ∑ ν ∈ f.support,
      (f.coeff ν * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  rw [linearMap_apply_eq_sum_coeff_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [blockTensorDualExcept_monomial, one_mul, smul_smul]

private theorem prod_update_apply [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (m : Dual R (MvPolynomial σ R))
    (g : ι → MvPolynomial σ R) :
    ∏ i : ι, Function.update l j m i (g i) = m (g j) * ∏ i ∈ Finset.univ.erase j, l i (g i) := by
  have hupd : (fun i ↦ Function.update l j m i (g i)) =
      Function.update (fun i ↦ l i (g i)) j (m (g j)) :=
    funext fun i ↦ Function.apply_update (fun k φ ↦ φ (g k)) l j m i
  rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]

/-- Applying a form {lean}`m` to {lean}`blockTensorDualExcept l j f` recovers
{lean}`blockTensorDual (Function.update l j m) f`. -/
theorem dual_apply_blockTensorDualExcept [Finite ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (m : Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    m (blockTensorDualExcept l j f) = blockTensorDual (Function.update l j m) f := by
  have := Fintype.ofFinite ι
  rw [blockTensorDualExcept_eq_sum, blockTensorDual_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_assoc, prod_update_apply, mul_comm (m _)]

/-- On a product of block polynomials {lean}`∏ i, rename (i, ·) (f i)`,
{lean}`blockTensorDualExcept l j` evaluates all blocks $`i \ne j` by $`l(i)` and leaves {lean}`f j`.
-/
theorem blockTensorDualExcept_prod_rename [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : ι → MvPolynomial σ R) :
    blockTensorDualExcept l j (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i)) =
      (∏ i ∈ Finset.univ.erase j, l i (f i)) • f j := by
  ext α
  have h :=
    dual_apply_blockTensorDualExcept l j (lcoeff R α)
      (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i))
  rw [blockTensorDual_prod_rename, prod_update_apply] at h
  rw [smul_eq_C_mul, coeff_C_mul, ← lcoeff_apply R α, h, lcoeff_apply, mul_comm]

/-- If {lean}`z` does not divide the {lean}`α`-coefficient of {lean}`blockTensorDualExcept l j f`,
then {lean}`α` is the {lean}`j`-th block slice {forward_lean}`(ν : ι × σ →₀ ℕ).curry j` of some
exponent $`\nu` whose coefficient in {lean}`f` is not divisible by {lean}`z` and whose remaining
block slices are not killed by $`l(i)` ($`i \ne j`). -/
theorem exists_of_not_dvd_coeff_blockTensorDualExcept [Finite ι] (f : MvPolynomial (ι × σ) R)
    {l : ι → Dual R (MvPolynomial σ R)} {j : ι} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (blockTensorDualExcept l j f).coeff α) :
    ∃ ν : ι × σ →₀ ℕ, ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  contrapose! h_coeff with h_all
  refine f.dvd_dual_apply_of_forall_monomial
    (m := (lcoeff R α).comp (blockTensorDualExcept l j)) fun ν h_dvd ↦ ?_
  simp only [LinearMap.comp_apply, lcoeff_apply, blockTensorDualExcept_monomial, one_mul,
    smul_monomial, coeff_monomial, smul_eq_mul, mul_one]
  by_cases h_part : ν.curry j = α
  · obtain ⟨i, hi, h_zero⟩ := h_all ν h_part h_dvd
    rw [ite_eq_left h_part.symm]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) h_zero
  · exact ite_eq_right (Ne.symm h_part)

/-- {lean}`blockTensorDualExcept l j f` has total degree at most {lean}`D` whenever every exponent
$`\nu` in the support of {lean}`f` has {lean}`j`-th block slice of degree at most {lean}`D`. -/
theorem blockTensorDualExcept_mem_restrictTotalDegree [Finite ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    blockTensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  classical
  have := Fintype.ofFinite ι
  rw [blockTensorDualExcept_eq_sum]
  refine Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ ?_
  rw [mem_restrictTotalDegree]
  exact (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end BlockTensorDual

end MvPolynomial
