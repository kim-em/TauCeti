/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Data.Nat.GCD
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Continued Dirichlet $`L`-functions of primitive characters

For a nonzero modulus $`n`, associating to each $`\chi` in {forward_lean}`DirichletCharacter ℂ n`
its primitive character {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter` produces a
finite family of continued Dirichlet $`L`-functions:

* At $`\chi = 1`, {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter` has level $`1` and
  its continued $`L`-function is {name}`riemannZeta`
  ({forward}`DirichletCharacter.LFunction_primitiveCharacter_one`), so splitting off $`\chi = 1`
  separates {name}`riemannZeta` from the product over $`\chi \ne 1`
  ({forward}`DirichletCharacter.prod_LFunction_primitiveCharacter_eq_riemannZeta_mul`).
* Any primitive character $`\psi` modulo $`m \mid n` lifting to $`\chi` has the same continued
  $`L`-function as {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter`
  ({forward}`DirichletCharacter.IsPrimitive.LFunction_eq_primitiveCharacter_of_changeLevel_eq`).
* Away from $`s = 1`, multiplying
  {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s`
  by the Euler factors
  {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))`
  deleted when raising level from {forward_lean}`(χ : DirichletCharacter ℂ n).conductor` to $`n`
  recovers
  {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, χ.LFunction s`
  ({forward}`DirichletCharacter.prod_LFunction_primitiveCharacter_mul_prod_eq_prod_LFunction`).
* Raising the level of $`\chi` does not change
  {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction`
  ({forward}`DirichletCharacter.LFunction_primitiveCharacter_changeLevel`); in particular, if
  {forward_lean}`(χ : DirichletCharacter ℂ n).mul (ψ : DirichletCharacter ℂ m)` is principal then
  $`\chi` and $`\psi^{-1}` have the same primitive $`L`-function
  ({forward}`DirichletCharacter.LFunction_primitiveCharacter_eq_of_mul_eq_one`).
* Each nonprincipal factor
  {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction` is entire, so the
  product over $`\chi \ne 1` is entire
  ({forward}`DirichletCharacter.differentiable_prod_LFunction_primitiveCharacter_ne_one`), while the
  full product is analytic away from $`s = 1`
  ({forward}`DirichletCharacter.analyticAt_prod_LFunction_primitiveCharacter`) and meromorphic on
  $`\mathbb{C}` ({forward}`DirichletCharacter.meromorphic_prod_LFunction_primitiveCharacter`).

## Main results

* {forward}`DirichletCharacter.LFunction_eq_riemannZeta_of_eq_one`,
  {forward}`DirichletCharacter.LFunction_primitiveCharacter_one`: the continued $`L`-function at
  level $`1` (and of {forward_lean}`(1 : DirichletCharacter ℂ n).primitiveCharacter`) equals
  {name}`riemannZeta`.
* {forward}`DirichletCharacter.IsPrimitive.LFunction_eq_primitiveCharacter_of_changeLevel_eq`: any
  primitive lift of $`\chi` has the same continued $`L`-function as
  {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter`.
* {forward}`DirichletCharacter.IsPrimitive.LFunction_primitiveCharacter`: a primitive character and
  its primitive character have the same continued $`L`-function.
* {forward}`DirichletCharacter.LFunction_primitiveCharacter_changeLevel`,
  {forward}`DirichletCharacter.LFunction_primitiveCharacter_eq_of_mul_eq_one`: raising the level
  does not change the primitive $`L`-function, and characters $`\chi`, $`\psi` with principal
  common-level product {forward_lean}`(χ : DirichletCharacter ℂ n).mul (ψ : DirichletCharacter ℂ m)`
  have the primitive $`L`-functions of $`\chi` and $`\psi^{-1}` equal.
* {forward}`DirichletCharacter.LFunction_mul_primitiveCharacter_eq_zero_iff`: comparing zeros of
  {forward_lean}`(χ : DirichletCharacter ℂ n).mul (ψ : DirichletCharacter ℂ m)` with those of
  {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.mul (ψ : DirichletCharacter ℂ m)`
  off the imaginary axis and away from a principal pole.
* {forward}`DirichletCharacter.prod_LFunction_primitiveCharacter_eq_riemannZeta_mul`: separates
  {name}`riemannZeta` from the $`\chi \ne 1` factors of
  {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s`.
* {forward}`DirichletCharacter.prod_LFunction_primitiveCharacter_mul_prod_eq_prod_LFunction`:
  Euler-factor comparison between
  {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s`
  and {forward_lean}`fun (n : ℕ) [NeZero n] (s : ℂ) => ∏ χ : DirichletCharacter ℂ n, χ.LFunction s`
  for $`s \ne 1`.
* {forward}`DirichletCharacter.differentiable_prod_LFunction_primitiveCharacter_ne_one`,
  {forward}`DirichletCharacter.analyticAt_prod_LFunction_primitiveCharacter`,
  {forward}`DirichletCharacter.meromorphic_prod_LFunction_primitiveCharacter`: regularity and
  meromorphy of the primitive-character $`L`-function products.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapter 9.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 4.
* For level reduction in quadratic twists, see the source's zero-density lemma for quadratic twists
  in the grh-lean project, the file Lib/Analytic/QuadraticTwist (revision 72fead1).
-/

public section

namespace DirichletCharacter

/-- A Dirichlet character whose level equals $`1` has continued $`L`-function equal to
{name}`riemannZeta`. -/
theorem LFunction_eq_riemannZeta_of_eq_one {m : ℕ} [NeZero m] (hm : m = 1)
    (ψ : DirichletCharacter ℂ m) : ψ.LFunction = riemannZeta := by
  subst hm
  exact LFunction_modOne_eq

/-- The continued $`L`-function of the primitive character of the principal character modulo
{lean}`n` ($`n \ne 0`) is the Riemann zeta function. -/
@[simp]
theorem LFunction_primitiveCharacter_one (n : ℕ) [NeZero n] :
    (1 : DirichletCharacter ℂ n).primitiveCharacter.LFunction = riemannZeta :=
  LFunction_eq_riemannZeta_of_eq_one conductor_one _

/-- A primitive character {lean}`ψ` of level $`m \mid n` ($`n \ne 0`) whose lift to level {lean}`n`
is {lean}`χ` has the same continued $`L`-function as {lean}`χ.primitiveCharacter`. -/
theorem IsPrimitive.LFunction_eq_primitiveCharacter_of_changeLevel_eq {m n : ℕ} [NeZero m]
    [NeZero n] {ψ : DirichletCharacter ℂ m} {χ : DirichletCharacter ℂ n}
    (hψ : ψ.IsPrimitive) (hm : m ∣ n) (hind : changeLevel hm ψ = χ) :
    ψ.LFunction = χ.primitiveCharacter.LFunction := by
  obtain ⟨rfl, rfl⟩ := hψ.eq_primitiveCharacter_of_changeLevel_eq hm hind
  rfl

/-- A primitive character of nonzero level has the same continued $`L`-function as its primitive
character. -/
theorem IsPrimitive.LFunction_primitiveCharacter {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) : χ.primitiveCharacter.LFunction = χ.LFunction :=
  (hχ.LFunction_eq_primitiveCharacter_of_changeLevel_eq dvd_rfl (changeLevel_self χ)).symm

/-- Lifting a character {lean}`χ` of nonzero level {lean}`m` to a nonzero multiple {lean}`n` of
{lean}`m` does not change the continued $`L`-function of its primitive character. -/
@[simp]
theorem LFunction_primitiveCharacter_changeLevel {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (hm : m ∣ n) :
    (changeLevel hm χ).primitiveCharacter.LFunction = χ.primitiveCharacter.LFunction :=
  (χ.primitiveCharacter_isPrimitive.LFunction_eq_primitiveCharacter_of_changeLevel_eq
    (χ.conductor_dvd_level.trans hm)
    (by rw [changeLevel_trans _ χ.conductor_dvd_level, changeLevel_primitiveCharacter])).symm

/-- If the common-level product {lean}`χ.mul ψ` of characters of nonzero levels is principal, then
{lean}`χ` and $`\psi^{-1}` induce the same primitive character, so their primitive characters have
the same continued $`L`-function. -/
theorem LFunction_primitiveCharacter_eq_of_mul_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (h : χ.mul ψ = 1) :
    χ.primitiveCharacter.LFunction = ψ⁻¹.primitiveCharacter.LFunction := by
  have : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [DirichletCharacter.mul] at h
  rw [← LFunction_primitiveCharacter_changeLevel χ (Nat.dvd_lcm_left m n),
    ← LFunction_primitiveCharacter_changeLevel ψ⁻¹ (Nat.dvd_lcm_right m n), map_inv,
    eq_inv_of_mul_eq_one_left h]

/-- Off the imaginary axis, replacing {lean}`χ` by its primitive character before twisting by
{lean}`ψ` preserves the zeros of the continued L-function. At $`s = 1` this compares values only
when the product is nonprincipal. -/
theorem LFunction_mul_primitiveCharacter_eq_zero_iff {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) {s : ℂ} (hs : s.re ≠ 0)
    (h : χ.primitiveCharacter.mul ψ ≠ 1 ∨ s ≠ 1) :
    (χ.mul ψ).LFunction s = 0 ↔ (χ.primitiveCharacter.mul ψ).LFunction s = 0 := by
  have hd : χ.conductor.lcm n ∣ m.lcm n :=
    Nat.lcm_dvd (χ.conductor_dvd_level.trans (Nat.dvd_lcm_left m n)) (Nat.dvd_lcm_right m n)
  have he : (χ.primitiveCharacter.mul ψ).changeLevel hd = χ.mul ψ := by
    simpa only [changeLevel_primitiveCharacter, changeLevel_self] using
      changeLevel_mul χ.primitiveCharacter ψ χ.conductor_dvd_level (dvd_refl n)
  rw [← he]
  exact LFunction_changeLevel_eq_zero_iff _ hd hs h

open scoped Classical in
/-- Splitting off the principal character $`\chi = 1` separates {lean}`riemannZeta s` from the
product of {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction s` over all
$`\chi` in {forward_lean}`DirichletCharacter ℂ n`. -/
theorem prod_LFunction_primitiveCharacter_eq_riemannZeta_mul (n : ℕ) [NeZero n] (s : ℂ) :
    (∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s) =
      riemannZeta s *
        ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction s := by
  rw [Finset.filter_ne', ← Finset.mul_prod_erase Finset.univ
    (fun χ : DirichletCharacter ℂ n ↦ χ.primitiveCharacter.LFunction s) (Finset.mem_univ 1),
    LFunction_primitiveCharacter_one]

/-- Away from $`s = 1`, multiplying the product of
{forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction s` over $`\chi` in
{forward_lean}`DirichletCharacter ℂ n` by the Euler factors deleted at primes dividing {lean}`n`
recovers the product of the level-{lean}`n` continued $`L`-functions
{forward_lean}`(χ : DirichletCharacter ℂ n).LFunction s`. -/
theorem prod_LFunction_primitiveCharacter_mul_prod_eq_prod_LFunction (n : ℕ) [NeZero n] {s : ℂ}
    (hs : s ≠ 1) :
    (∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s) *
        (∏ χ : DirichletCharacter ℂ n,
          ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) =
      ∏ χ : DirichletCharacter ℂ n, χ.LFunction s := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [← LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (.inr hs),
    χ.changeLevel_primitiveCharacter]

open scoped Classical in
/-- The product of {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction` over
all nonprincipal characters $`\chi` modulo {lean}`n` ($`n \ne 0`) is entire. -/
theorem differentiable_prod_LFunction_primitiveCharacter_ne_one (n : ℕ) [NeZero n] :
    Differentiable ℂ fun z ↦
      ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction z :=
  Differentiable.fun_finsetProd fun χ hχ ↦
    differentiable_LFunction (mt χ.primitiveCharacter_eq_one_iff.mp (Finset.mem_filter.mp hχ).2)

/-- Away from $`s = 1`, the product of
{forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction` over all characters
$`\chi` modulo {lean}`n` ($`n \ne 0`) is analytic at {lean}`s`. -/
theorem analyticAt_prod_LFunction_primitiveCharacter (n : ℕ) [NeZero n] {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ
      (fun z ↦ ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction z) s := by
  classical
  rw [funext (prod_LFunction_primitiveCharacter_eq_riemannZeta_mul n)]
  exact (analyticOn_riemannZeta s hs).mul
    ((differentiable_prod_LFunction_primitiveCharacter_ne_one n).analyticAt s)

/-- The product of {forward_lean}`(χ : DirichletCharacter ℂ n).primitiveCharacter.LFunction` over
all characters $`\chi` modulo {lean}`n` ($`n \ne 0`) is meromorphic on $`\mathbb{C}`. -/
theorem meromorphic_prod_LFunction_primitiveCharacter (n : ℕ) [NeZero n] :
    Meromorphic fun z ↦ ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction z := by
  classical
  rw [funext (prod_LFunction_primitiveCharacter_eq_riemannZeta_mul n)]
  exact fun z ↦ (TauCeti.meromorphic_riemannZeta z).mul
    ((differentiable_prod_LFunction_primitiveCharacter_ne_one n).analyticAt z).meromorphicAt

end DirichletCharacter
