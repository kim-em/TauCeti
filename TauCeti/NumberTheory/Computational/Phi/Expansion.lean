/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\varphi`-adic expansion of a polynomial and the coefficient valuation

Let $`\varphi` be a monic polynomial of positive degree $`m` over a commutative ring. Every
polynomial $`f` is a finite sum $`f = \sum a_i \cdot \varphi^i` with $`\deg a_i < m`, and the
coefficients are unique. They are computed by repeated division with remainder:
$`a_i = (f \mathbin{/_m} \varphi^i) \mathbin{\%_m} \varphi`, which is
{forward_lean (ns := TauCeti.Computational)}`phiExpansion φ f i`. Dividing by $`\varphi^i` and then
by $`\varphi` is dividing by $`\varphi^{i + 1}`
({name}`Polynomial.divByMonic_divByMonic`), so
$`f \mathbin{/_m} \varphi^i = a_i + \varphi \cdot (f \mathbin{/_m} \varphi^{i + 1})`, and induction
gives $`f = \sum_{i < n} a_i \cdot \varphi^i + \varphi^n \cdot (f \mathbin{/_m} \varphi^n)` for
every $`n`. The quotient $`f \mathbin{/_m} \varphi^n` vanishes once $`n \cdot m > \deg f`, which
gives the reconstruction and the vanishing of the coefficients beyond $`\deg f / m`. For uniqueness,
the remainder and the quotient of $`a + \varphi \cdot g` by $`\varphi` are $`a` and $`g` when
$`\deg a < m`.

For $`a \in \mathbb{Z}[X]`, {forward_lean (ns := TauCeti.Computational)}`coefficientValuation p a`
is the least {forward_lean}`padicValInt p` of a nonzero coefficient of $`a`, and
{lean}`(⊤ : WithTop ℕ)` for $`a = 0`; for prime $`p` this is the Gauss valuation. The zero
coefficients are left out, so the junk value {forward_lean}`padicValInt p 0 = 0` never enters the
minimum. For $`p \ne 1`, $`p^N` divides every coefficient of $`a` exactly when
{forward_lean (ns := TauCeti.Computational)}`N ≤ coefficientValuation p a`.

## Main definitions

* {forward}`TauCeti.Computational.phiExpansion`: the $`i`-th coefficient of $`f` in base $`\varphi`.
* {forward}`TauCeti.Computational.coefficientValuation`: the least {forward_lean}`padicValInt p` of
  a nonzero coefficient of an integer polynomial; for prime $`p`, its Gauss valuation.

## Main results

* {forward}`TauCeti.Computational.phiExpansion_zero`,
  {forward}`TauCeti.Computational.phiExpansion_succ`: the coefficient of index $`0` is
  $`f \mathbin{\%_m} \varphi`, and the coefficient of index $`i + 1` is the coefficient of index
  $`i` of $`f \mathbin{/_m} \varphi`.
* {forward}`TauCeti.Computational.sum_phiExpansion_mul_pow`: the reconstruction
  $`\sum_{i \le \deg f / \deg \varphi} \operatorname{phiExpansion}(\varphi, f, i) \cdot \varphi^i = f`.
* {forward}`TauCeti.Computational.degree_phiExpansion_lt`,
  {forward}`TauCeti.Computational.natDegree_phiExpansion_lt`: the coefficients have degree below
  $`\deg \varphi`.
* {forward}`TauCeti.Computational.phiExpansion_eq_zero_of_lt`: the coefficients beyond
  $`\deg f / \deg \varphi` vanish.
* {forward}`TauCeti.Computational.phiExpansion_sum_mul_pow`: uniqueness of the expansion.
* {forward}`TauCeti.Computational.phiExpansion_X`: for $`\varphi = X` the coefficients are
  $`C(\operatorname{coeff}(f, i))`.
* {forward}`TauCeti.Computational.le_coefficientValuation_iff`:
  {forward_lean (ns := TauCeti.Computational)}`N ≤ coefficientValuation p a` exactly when $`p^N`
  divides every coefficient of $`a`.
* {forward}`TauCeti.Computational.coefficientValuation_eq_iff`:
  {forward_lean (ns := TauCeti.Computational)}`coefficientValuation p a = N` exactly when $`p^N`
  divides every coefficient of $`a` and $`p^{N + 1}` does not divide some coefficient.
* {forward}`TauCeti.Computational.coefficientValuation_C_eq`:
  {forward_lean (ns := TauCeti.Computational)}`Polynomial.C (c : ℤ)` has coefficient valuation $`N`
  when $`p^N` divides $`c` and $`p^{N + 1}` does not.
* {forward}`TauCeti.Computational.coefficientValuation_le`: a nonzero coefficient bounds the
  coefficient valuation from above.
* {forward}`TauCeti.Computational.coefficientValuation_C`,
  {forward}`TauCeti.Computational.coefficientValuation_intCast`: a nonzero constant $`c` has
  coefficient valuation {forward_lean}`padicValInt p c`.
* {forward}`TauCeti.Computational.coefficientValuation_eq_top_iff`: the coefficient valuation is
  {lean}`(⊤ : WithTop ℕ)` only for $`a = 0`.

The file ends with computed checks: over $`\mathbb{Z}`, $`X^2 = 1 + 2 (X - 1) + (X - 1)^2`,
$`3 X + 9` has $`3`-adic coefficient valuation $`1`, and $`X^2` has coefficient valuation $`0`.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, §1.2, Definition 1.6, p. 7.
-/

public section

open Polynomial Finset

namespace TauCeti.Computational

variable {R : Type*} [CommRing R] {φ : R[X]}

/-- The {lean}`i`-th coefficient of {lean}`f` in base {lean}`φ`: {lean}`(f /ₘ φ ^ i) %ₘ φ`. -/
noncomputable def phiExpansion (φ f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ φ ^ i) %ₘ φ

/-- The least {lean}`padicValInt p` of a nonzero coefficient of {lean}`a`, and
{lean}`(⊤ : WithTop ℕ)` for the zero polynomial. For prime {lean}`p` this is the Gauss valuation of
{lean}`a`. -/
noncomputable def coefficientValuation (p : ℕ) (a : ℤ[X]) : WithTop ℕ :=
  a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ)

theorem phiExpansion_def (φ f : R[X]) (i : ℕ) : phiExpansion φ f i = (f /ₘ φ ^ i) %ₘ φ :=
  (rfl)

theorem coefficientValuation_def (p : ℕ) (a : ℤ[X]) :
    coefficientValuation p a =
      a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ) :=
  (rfl)

/-- Every coefficient of the expansion of $`0` is $`0`. -/
@[simp]
theorem phiExpansion_zero_poly (φ : R[X]) (i : ℕ) : phiExpansion φ 0 i = 0 := by
  simp [phiExpansion_def]

/-- The coefficient of index $`0` of {lean}`f` in base {lean}`φ` is the remainder {lean}`f %ₘ φ`. -/
@[simp]
theorem phiExpansion_zero (φ f : R[X]) : phiExpansion φ f 0 = f %ₘ φ := by
  rw [phiExpansion_def, pow_zero, divByMonic_one]

/-- The $`(i + 1)`-st coefficient of {lean}`f` in base {lean}`φ` is the {lean}`i`-th coefficient of
{lean}`f /ₘ φ`. -/
theorem phiExpansion_succ (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    phiExpansion φ f (i + 1) = phiExpansion φ (f /ₘ φ) i := by
  rw [phiExpansion_def, phiExpansion_def, divByMonic_divByMonic hφ, ← pow_succ']

/-- After {lean}`n` steps of the expansion, {lean}`f` is the partial sum of the first {lean}`n`
terms plus {lean}`φ ^ n * (f /ₘ φ ^ n)`. -/
theorem sum_phiExpansion_mul_pow_add (hφ : φ.Monic) (f : R[X]) (n : ℕ) :
    ∑ i ∈ range n, phiExpansion φ f i * φ ^ i + φ ^ n * (f /ₘ φ ^ n) = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [← ih, ← modByMonic_add_div (f /ₘ φ ^ n) φ,
      divByMonic_divByMonic (hφ.pow n), ← pow_succ]
    rw [sum_range_succ, phiExpansion_def]
    ring

/-- *Reconstruction.* For {lean}`φ` monic of positive degree, {lean}`f` is the sum of its
coefficients in base {lean}`φ` times the powers of {lean}`φ`, up to the index
{lean}`f.natDegree / φ.natDegree`. -/
theorem sum_phiExpansion_mul_pow (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) :
    ∑ i ∈ range (f.natDegree / φ.natDegree + 1), phiExpansion φ f i * φ ^ i = f := by
  have h := sum_phiExpansion_mul_pow_add hφ f (f.natDegree / φ.natDegree + 1)
  rwa [hφ.divByMonic_pow_eq_zero_of_div_lt hm (Nat.lt_succ_self _), mul_zero, add_zero] at h

/-- Every coefficient in base a monic {lean}`φ` has degree below the degree of {lean}`φ`. -/
theorem degree_phiExpansion_lt [Nontrivial R] (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).degree < φ.degree :=
  degree_modByMonic_lt _ hφ

/-- For {lean}`φ` monic of positive degree, every coefficient in base {lean}`φ` has
{name}`natDegree` below {lean}`φ.natDegree`. -/
theorem natDegree_phiExpansion_lt (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).natDegree < φ.natDegree :=
  natDegree_modByMonic_lt _ hφ fun h ↦ by simp [h] at hm

/-- The coefficients of {lean}`f` in base a monic {lean}`φ` vanish beyond the index
{lean}`f.natDegree / φ.natDegree`. -/
theorem phiExpansion_eq_zero_of_lt (hφ : φ.Monic) {f : R[X]} {i : ℕ}
    (hi : f.natDegree / φ.natDegree < i) : phiExpansion φ f i = 0 := by
  nontriviality R
  rcases Nat.eq_zero_or_pos φ.natDegree with hm | hm
  · simp [phiExpansion_def, eq_one_of_monic_natDegree_zero hφ hm]
  rw [phiExpansion_def, hφ.divByMonic_pow_eq_zero_of_div_lt hm hi, zero_modByMonic]

/-- *Uniqueness.* If $`a(j)` has degree below the degree of a monic {lean}`φ` for every $`j < n`,
then for $`i < n` the {lean}`i`-th coefficient of {lean}`∑ j ∈ range n, a j * φ ^ j` in base
{lean}`φ` is {lean}`a i`. -/
theorem phiExpansion_sum_mul_pow (hφ : φ.Monic) {a : ℕ → R[X]} {n : ℕ}
    (ha : ∀ j < n, (a j).degree < φ.degree) {i : ℕ} (hi : i < n) :
    phiExpansion φ (∑ j ∈ range n, a j * φ ^ j) i = a i := by
  nontriviality R
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have hsum : ∑ j ∈ range (n + 1), a j * φ ^ j = φ * ∑ j ∈ range n, a (j + 1) * φ ^ j + a 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      exact congrArg (· + a 0) (sum_congr rfl fun j _ ↦ by ring)
    rw [hsum]
    rcases i with _ | i
    · rw [phiExpansion_zero, hφ.modByMonic_mul_add, (modByMonic_eq_self_iff hφ).2 (ha 0 (by omega))]
    · rw [phiExpansion_succ hφ, hφ.divByMonic_mul_add,
        (divByMonic_eq_zero_iff hφ).2 (ha 0 (by omega)), add_zero]
      exact ih (a := fun j ↦ a (j + 1)) (fun j hj ↦ ha (j + 1) (by omega)) (by omega)

/-- In base {name}`X`, the coefficients of {lean}`f` are the constant polynomials
{lean}`C (f.coeff i)`. -/
@[simp]
theorem phiExpansion_X (f : R[X]) (i : ℕ) : phiExpansion X f i = C (f.coeff i) := by
  nontriviality R
  have h := phiExpansion_sum_mul_pow monic_X (a := fun j ↦ C (f.coeff j))
    (n := f.natDegree + i + 1) (i := i) (fun j _ ↦ degree_C_le.trans_lt (by simp)) (by omega)
  rwa [← as_sum_range_C_mul_X_pow' f (by omega)] at h

/-- The coefficient valuation of $`0` is {lean}`(⊤ : WithTop ℕ)`. -/
@[simp]
theorem coefficientValuation_zero (p : ℕ) : coefficientValuation p 0 = ⊤ := by
  simp [coefficientValuation_def]

/-- The coefficient valuation is {lean}`(⊤ : WithTop ℕ)` only for the zero polynomial. -/
@[simp]
theorem coefficientValuation_eq_top_iff {p : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = ⊤ ↔ a = 0 := by
  rw [coefficientValuation_def, Finset.inf_eq_top_iff, ← support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  simp

/-- A nonzero coefficient of {lean}`a` bounds the coefficient valuation of {lean}`a` from above. -/
theorem coefficientValuation_le {p : ℕ} {a : ℤ[X]} {i : ℕ} (h : a.coeff i ≠ 0) :
    coefficientValuation p a ≤ padicValInt p (a.coeff i) := by
  rw [coefficientValuation_def]
  exact Finset.inf_le (mem_support_iff.2 h)

/-- The coefficient valuation of a nonzero constant {lean}`c` is {lean}`padicValInt p c`. -/
theorem coefficientValuation_C (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (C c) = padicValInt p c := by
  rw [coefficientValuation_def, support_C hc, Finset.inf_singleton, coeff_C_zero]

/-- The coefficient valuation of a nonzero integer {lean}`c`, as a constant polynomial, is
{lean}`padicValInt p c`. This is the simp normal form of {name}`coefficientValuation_C`, since
{tactic}`simp` rewrites {lean}`C c` to $`(c : \mathbb{Z}[X])`. -/
@[simp]
theorem coefficientValuation_intCast (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (c : ℤ[X]) = padicValInt p c := by
  rw [← eq_intCast C c, coefficientValuation_C p hc]

/-- For $`p \ne 1`, {lean}`N` is at most the coefficient valuation of {lean}`a` exactly when $`p^N`
divides every coefficient of {lean}`a`. -/
theorem le_coefficientValuation_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    (N : WithTop ℕ) ≤ coefficientValuation p a ↔ ∀ i, (p : ℤ) ^ N ∣ a.coeff i := by
  simp only [coefficientValuation_def, Finset.le_inf_iff, mem_support_iff, Nat.cast_le]
  refine forall_congr' fun i ↦ ?_
  rw [padicValInt_dvd_iff_of_ne_one hp]
  tauto

/-- For $`p \ne 1`, the coefficient valuation of {lean}`a` is {lean}`N` exactly when $`p^N` divides
every coefficient of {lean}`a` and $`p^{N + 1}` does not divide some coefficient of {lean}`a`. -/
theorem coefficientValuation_eq_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = N ↔
      (∀ i, (p : ℤ) ^ N ∣ a.coeff i) ∧ ∃ i, ¬(p : ℤ) ^ (N + 1) ∣ a.coeff i := by
  have hsucc := le_coefficientValuation_iff hp (N := N + 1) (a := a)
  rw [← le_coefficientValuation_iff hp]
  constructor
  · intro h
    refine ⟨h.ge, ?_⟩
    by_contra! h'
    have h1 := hsucc.2 h'
    rw [h, Nat.cast_le] at h1
    omega
  · rintro ⟨h1, i, hi⟩
    refine le_antisymm (not_lt.1 fun h ↦ ?_) h1
    rw [Nat.cast_add, Nat.cast_one] at hsucc
    exact hi (hsucc.1 (ENat.natCast_add_one_le_iff.2 h) i)

/-- If $`p^N` divides {lean}`c` and $`p^{N + 1}` does not, then the constant {lean}`C c` has
coefficient valuation {lean}`N`. -/
theorem coefficientValuation_C_eq {p : ℕ} {c : ℤ} {N : ℕ} (h1 : (p : ℤ) ^ N ∣ c)
    (h2 : ¬(p : ℤ) ^ (N + 1) ∣ c) : coefficientValuation p (C c) = N := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp at h2
  refine (coefficientValuation_eq_iff hp).2 ⟨fun i ↦ ?_, 0, by simpa using h2⟩
  rw [coeff_C]
  split_ifs
  · simpa using h1
  · exact dvd_zero _

example : phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 0 = 1 ∧ phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 1 = 2 ∧
    phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 2 = 1 := by
  have hφ : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hdeg : (X - 1 : ℤ[X]).degree = 1 := by simpa using degree_X_sub_C (1 : ℤ)
  have ha : ∀ j < 3, (C (Nat.choose 2 j : ℤ)).degree < (X - 1 : ℤ[X]).degree :=
    fun _ _ ↦ degree_C_le.trans_lt (by rw [hdeg]; exact zero_lt_one)
  have hsum : ∑ j ∈ range 3, C (Nat.choose 2 j : ℤ) * (X - 1) ^ j = (X ^ 2 : ℤ[X]) := by
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
    ring
  have h (i : ℕ) (hi : i < 3) := phiExpansion_sum_mul_pow hφ ha hi
  simp only [hsum] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0 (by norm_num)
  · simpa using h 1 (by norm_num)
  · simpa using h 2 (by norm_num)

example : coefficientValuation 3 (C 3 * X + C 9) = 1 := by
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro i
    rcases i with _ | _ | i <;> simp
  have h2 : ¬ ((2 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro h
    have := h 1
    norm_num [coeff_C] at this
  generalize coefficientValuation 3 (C 3 * X + C 9) = v at h1 h2
  induction v using WithTop.recTopCoe with
  | top => simp at h2
  | coe v =>
    have h1' : 1 ≤ v := WithTop.coe_le_coe.1 h1
    have h2' : ¬ 2 ≤ v := fun h ↦ h2 (WithTop.coe_le_coe.2 h)
    obtain rfl : v = 1 := by omega
    exact WithTop.coe_one

example (p : ℕ) : coefficientValuation p (X ^ 2) = 0 := by
  have h := coefficientValuation_le (p := p) (a := (X ^ 2 : ℤ[X])) (i := 2) (by simp)
  rw [coeff_X_pow_self, padicValInt.one, Nat.cast_zero] at h
  exact le_antisymm h zero_le

end TauCeti.Computational
