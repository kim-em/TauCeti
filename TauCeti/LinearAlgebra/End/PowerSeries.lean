/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series in a locally nilpotent endomorphism

Let $`f` be an endomorphism of a module $`M` over a commutative semiring $`R` which is *locally
nilpotent*: every vector is killed by some power of $`f`, the power depending on the vector. Then
for every formal power series $`\varphi = \sum a_i X^i` over $`R` the series

$`\varphi(f)(x) = \sum a_i \cdot f^i(x)`

is a finite sum at every vector $`x`. This defines an $`R`-algebra homomorphism
$`R[[X]] \to \operatorname{End}_R(M)`, {forward}`Module.End.locallyNilpotentAeval` applied to $`f`
and the local nilpotence hypothesis, which sends $`X` to $`f` and extends polynomial evaluation
{name}`Polynomial.aeval` at $`f`.

No uniform nilpotence bound is needed. The basic example is the derivative $`d / dX` of a polynomial
ring, which kills each polynomial of degree less than $`n` after $`n` steps but, over $`\mathbb{Q}`,
is not nilpotent: power series in $`d / dX` are translation-invariant operators on polynomials.

Since the evaluation is multiplicative, a power series which is a unit (for instance one with
constant coefficient $`1` over a field) evaluates to an automorphism of $`M`, whose inverse is the
evaluation of the inverse series.

## Main definitions

* {forward}`Module.End.locallyNilpotentAeval` applied to $`f` and hf: evaluation of power series at
  a locally nilpotent endomorphism, as an algebra homomorphism.

## Main results

* {forward}`Module.End.locallyNilpotentAeval_apply_eq_sum`: at a vector killed by $`f^k`, the
  evaluation of $`\varphi` is the series of $`\varphi` truncated at length $`k`.
* {forward}`Module.End.locallyNilpotentAeval_X`: the variable evaluates to $`f`.
* {forward}`Module.End.locallyNilpotentAeval_coe`: on polynomials the evaluation is
  {name}`Polynomial.aeval` at $`f`.
-/

public section

open Finset PowerSeries

namespace Module.End

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (f : Module.End R M)
  (hf : ∀ x, ∃ n, (f ^ n) x = 0)

/-- A power series in {lean}`f` maps a vector killed by $`f^k` to a vector killed by $`f^k`. -/
private theorem pow_locallyNilpotentSeries_coeff_eq_zero (φ : R⟦X⟧) {x : M} {k : ℕ}
    (hk : (f ^ k) x = 0) : (f ^ k) (locallyNilpotentSeries f hf (coeff · φ) x) = 0 := by
  rw [locallyNilpotentSeries_apply_eq_sum f hf _ hk, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, ← _root_.mul_apply_eq_comp, pow_mul_comm, _root_.mul_apply_eq_comp, hk, map_zero,
    smul_zero]

/-- Power series in {lean}`f` multiply by composition: the series of $`\varphi \psi` is the series
of {lean}`φ` applied to the series of {lean}`ψ`. -/
private theorem locallyNilpotentSeries_coeff_mul (φ ψ : R⟦X⟧) (x : M) :
    locallyNilpotentSeries f hf (coeff · (φ * ψ)) x =
      locallyNilpotentSeries f hf (coeff · φ) (locallyNilpotentSeries f hf (coeff · ψ) x) := by
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentSeries_apply_eq_sum f hf (coeff · φ)
      (pow_locallyNilpotentSeries_coeff_eq_zero f hf ψ hk),
    locallyNilpotentSeries_apply_eq_sum f hf (coeff · ψ) hk,
    locallyNilpotentSeries_apply_eq_sum f hf (coeff · (φ * ψ)) hk]
  -- Both sides are the sum of `(aᵢ bⱼ) • fⁱ⁺ʲ x` over the pairs with `i + j < k`.
  have hleft (m : ℕ) : coeff m (φ * ψ) • (f ^ m) x =
      ∑ i ∈ range (m + 1), (coeff i φ * coeff (m - i) ψ) • (f ^ (i + (m - i))) x := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i φ * coeff j ψ),
      sum_smul]
    exact sum_congr rfl fun i hi ↦ by
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  have hright (i : ℕ) (hi : i ∈ range k) : coeff i φ • (f ^ i) (∑ j ∈ range k,
      coeff j ψ • (f ^ j) x) = ∑ j ∈ range (k - i), (coeff i φ * coeff j ψ) •
        (f ^ (i + j)) x := by
    have hki : (f ^ (k - i)) ((f ^ i) x) = 0 := by
      rw [← _root_.mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (mem_range.mp hi).le, hk]
    have hcomm (j : ℕ) : (f ^ i) ((f ^ j) x) = (f ^ j) ((f ^ i) x) := by
      rw [← _root_.mul_apply_eq_comp, pow_mul_comm, _root_.mul_apply_eq_comp]
    simp only [map_sum, map_smul, hcomm]
    rw [sum_range_smul_pow_apply_eq_of_le f (fun j ↦ coeff j ψ) hki (Nat.sub_le k i), smul_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [smul_smul, ← _root_.mul_apply_eq_comp, ← pow_add, add_comm j]
  simp_rw [hleft]
  rw [sum_range_diag_flip k fun i j ↦ (coeff i φ * coeff j ψ) • (f ^ (i + j)) x]
  exact (sum_congr rfl hright).symm

/-- *Power series in a locally nilpotent endomorphism.* If every vector of {lean}`M` is killed by
some power of {lean}`f`, the series $`\varphi(f)(x) = \sum a_i \cdot f^i(x)` of a power series
$`\varphi = \sum a_i X^i` is a finite sum at every vector $`x`, and $`\varphi \mapsto \varphi (f)`
is an {lean}`R`-algebra homomorphism. -/
noncomputable def locallyNilpotentAeval : R⟦X⟧ →ₐ[R] Module.End R M where
  toFun φ := locallyNilpotentSeries f hf (coeff · φ)
  map_one' := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [locallyNilpotentSeries_apply_eq_sum f hf _ (pow_map_zero_of_le k.le_succ hk),
      sum_range_succ']
    simp [coeff_one]
  map_mul' φ ψ := LinearMap.ext fun x ↦ by
    rw [_root_.mul_apply_eq_comp, locallyNilpotentSeries_coeff_mul]
  map_zero' := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [locallyNilpotentSeries_apply_eq_sum f hf _ hk]
    simp
  map_add' φ ψ := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [LinearMap.add_apply, locallyNilpotentSeries_apply_eq_sum f hf (coeff · φ) hk,
      locallyNilpotentSeries_apply_eq_sum f hf (coeff · ψ) hk,
      locallyNilpotentSeries_apply_eq_sum f hf (coeff · (φ + ψ)) hk, ← sum_add_distrib]
    simp only [map_add, add_smul]
  commutes' r := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [locallyNilpotentSeries_apply_eq_sum f hf _ (pow_map_zero_of_le k.le_succ hk),
      sum_range_succ', Module.algebraMap_end_apply]
    simp [coeff_C]

/-- *Power series in {lean}`f` as truncated series.* At a vector killed by $`f^k`, the power series
$`\varphi = \sum a_i X^i` in {lean}`f` is the series $`\sum a_i \cdot f^i(x)` truncated at length
{lean}`k`. -/
theorem locallyNilpotentAeval_apply_eq_sum (φ : R⟦X⟧) {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    locallyNilpotentAeval f hf φ x = ∑ i ∈ range k, coeff i φ • (f ^ i) x :=
  locallyNilpotentSeries_apply_eq_sum f hf _ hk

/-- The variable {name}`X` evaluates to {lean}`f`. -/
@[simp]
theorem locallyNilpotentAeval_X : locallyNilpotentAeval f hf X = f := LinearMap.ext fun x ↦ by
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentAeval_apply_eq_sum f hf X (pow_map_zero_of_le (k.le_add_left 2) hk),
    sum_eq_single 1 (fun i _ hi ↦ by simp [coeff_X, hi])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  simp

/-- On polynomials, evaluation at a locally nilpotent endomorphism is {name}`Polynomial.aeval` at
$`f`. -/
@[simp]
theorem locallyNilpotentAeval_coe (p : Polynomial R) :
    locallyNilpotentAeval f hf p = Polynomial.aeval f p := by
  have h : (locallyNilpotentAeval f hf).comp (Polynomial.coeToPowerSeries.algHom R) =
      Polynomial.aeval f :=
    Polynomial.algHom_ext (by simp)
  rw [← h]
  simp

end Module.End
