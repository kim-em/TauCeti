/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import scripts.DocRoles

set_option doc.verso true

/-!
# Ladder relations for the Hermite functions

This file adds the *ladder relations* to the Hermite function object API
({name}`TauCeti.hermiteFunction`, $`\psi_n(x) = H_n(x\sqrt{2}) \exp(-x^2/2) / \sqrt{n!\sqrt{\pi}}`).

The two relations expose how the position operator $`x\cdot` and the derivative $`d/dx` shift the
Hermite index:

* {forward}`TauCeti.mul_hermiteFunction` —
  $`x\cdot\psi_n = \sqrt{(n+1)/2}\cdot\psi_{n+1} + \sqrt{n/2}\cdot\psi_{n-1}`;
* {forward}`TauCeti.hasDerivAt_hermiteFunction` (and its {name}`deriv` form
  {forward}`TauCeti.deriv_hermiteFunction`) —
  $`\psi_n' = \sqrt{n/2}\cdot\psi_{n-1} - \sqrt{(n+1)/2}\cdot\psi_{n+1}`.

Adding and subtracting them yields the annihilation/creation identities for the ladder operators
$`a = (x + d/dx)/\sqrt{2}` and $`a^\dagger = (x - d/dx)/\sqrt{2}`:

* {forward}`TauCeti.mul_add_deriv_hermiteFunction` —
  $`x\cdot\psi_n + \psi_n' = \sqrt{2n}\cdot\psi_{n-1}` (the annihilation identity,
  $`a \psi_n = \sqrt{n} \psi_{n-1}`);
* {forward}`TauCeti.mul_sub_deriv_hermiteFunction` —
  $`x\cdot\psi_n - \psi_n' = \sqrt{2(n+1)}\cdot\psi_{n+1}` (the creation identity,
  $`a^\dagger \psi_n = \sqrt{n+1} \psi_{n+1}`).

All four relations are stated purely pointwise, with no integration involved; the Schwartz-space
ladder operators
{name (scope := "TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator")}`TauCeti.hermiteAnnihilationCLM`
and
{name (scope := "TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator")}`TauCeti.hermiteCreationCLM`
reuse them.

The $`n = 0` boundary is covered by the $`\sqrt{n/2} = 0` coefficient, which annihilates the
(Nat-clamped) $`\psi_{n-1}` term, so the relations hold uniformly for all $`n : \mathbb{N}`.

Summed over $`k < n`, the position relation telescopes to the *Christoffel–Darboux formula*
{forward}`TauCeti.sub_mul_sum_hermiteFunction_mul`:
$`(x - y) \sum_{k<n} \psi_k(x) \psi_k(y) = \sqrt{n/2} (\psi_n(x) \psi_{n-1}(y) - \psi_{n-1}(x) \psi_n(y))`.
-/

public section

namespace TauCeti

open Polynomial

/-- The Hermite normalization $`\sqrt{n!\cdot\sqrt{\pi}}` at successor index:
$`\sqrt{(n+1)!\cdot\sqrt{\pi}} = \sqrt{n+1}\cdot\sqrt{n!\cdot\sqrt{\pi}}`. -/
private lemma normFactor_succ (n : ℕ) :
    Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi)
      = Real.sqrt (n + 1) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- $`\sqrt{4} = 2`, used to split the square factor out of $`\sqrt{2k}`. -/
private lemma sqrt_four : Real.sqrt 4 = 2 := by
  calc
    Real.sqrt 4 = Real.sqrt (2 ^ 2 : ℝ) := by norm_num
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- $`2\cdot\sqrt{k/2} = \sqrt{2k}`: the coefficient identity behind the ladder-operator
normalizations. Regroup $`2\cdot k = 4\cdot(k/2)` so the square factor $`\sqrt{4} = 2` splits off
$`\sqrt{k/2}`. -/
private lemma two_mul_sqrt_half (k : ℝ) : 2 * Real.sqrt (k / 2) = Real.sqrt (2 * k) :=
  calc 2 * Real.sqrt (k / 2)
      = Real.sqrt 4 * Real.sqrt (k / 2) := by rw [sqrt_four]
    _ = Real.sqrt (4 * (k / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * k) := by congr 1; ring

/-- $`\sqrt{1/2}\cdot\sqrt{2} = 1`: the coefficient collapsing the $`n = 0` boundary of the ladder
relations, where the {forward_lean}`√((n+1)/2) = √(1/2)` prefactor meets the $`\sqrt{2}` from the
$`x\sqrt{2}` argument of $`H_0`. -/
private lemma sqrt_half_mul_sqrt_two : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
  calc
    Real.sqrt (1 / 2) * Real.sqrt 2 = Real.sqrt ((1 : ℝ) / 2 * 2) :=
      (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt 1 := by norm_num
    _ = 1 := Real.sqrt_one

/-- The Gaussian-weighted derivative factor produces the lower Hermite mode:
$`H'_n(x\sqrt{2})\cdot\sqrt{2}\cdot e^{-x^2/2} / \sqrt{n!\sqrt{\pi}} = \sqrt{2n}\cdot\psi_{n-1}(x)`.
This isolates the normalization bookkeeping that the derivative ladder relation shares with nothing
else: it turns the $`d/dx` of the polynomial part into a clean multiple of $`\psi_{n-1}`, so
{forward}`hasDerivAt_hermiteFunction` reduces to {forward}`mul_hermiteFunction` by pure algebra. At
$`n = 0` both sides vanish. -/
private lemma sqrt_two_mul_aeval_derivative_hermite (n : ℕ) (x : ℝ) :
    aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2 * Real.exp (-(x ^ 2 / 2))
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
      = Real.sqrt (2 * (n : ℝ)) * hermiteFunction (n - 1) x := by
  rw [Polynomial.derivative_hermite, map_mul, map_natCast]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [hermiteFunction_def, normFactor_succ]
    set e := Real.exp (-((x : ℝ) ^ 2 / 2))
    set N := Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
    have hN0 : N ≠ 0 := (sqrt_factorial_mul_sqrt_pi_pos m).ne'
    have hsm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hmul2 : Real.sqrt (2 * ((m : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    push_cast
    rw [hmul2]
    field_simp
    linear_combination (-(e * aeval (x * Real.sqrt 2) (hermite m))) * hsq

/-- *Position ladder relation.* Multiplying $`\psi_n` by {lean}`x` mixes the neighbouring modes:
$`x\cdot\psi_n = \sqrt{(n+1)/2}\cdot\psi_{n+1} + \sqrt{n/2}\cdot\psi_{n-1}`. -/
@[grind =]
theorem mul_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x
        + Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x := by
  rcases n with _ | m
  · -- `n = 0`: the `√(n/2)` term drops out and the prefactor `√(1/2)·√2` collapses to `1`
    simp only [Nat.cast_zero, zero_add, Nat.zero_sub, hermiteFunction_one, zero_div,
      Real.sqrt_zero, zero_mul, add_zero]
    linear_combination (-(x * hermiteFunction 0 x)) * sqrt_half_mul_sqrt_two
  · -- successor case: reduce to the recurrence `√2·x·Hₘ₊₁ = Hₘ₊₂ + (m+1)·Hₘ`
    -- the evaluated three-term recurrence `Polynomial.aeval_hermite_add_two`
    -- (`H_{m+2} = X·H_{m+1} - (m+1)·Hₘ`), rearranged to isolate the `(x√2)·H_{m+1}` term
    have hrec : (x * Real.sqrt 2) * aeval (x * Real.sqrt 2) (hermite (m + 1)) =
        aeval (x * Real.sqrt 2) (hermite (m + 1 + 1))
          + ((m : ℝ) + 1) * aeval (x * Real.sqrt 2) (hermite m) := by
      linear_combination -aeval_hermite_add_two (x * Real.sqrt 2) m
    simp only [Nat.add_sub_cancel]
    rw [hermiteFunction_def, hermiteFunction_def, hermiteFunction_def,
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    simp only [normFactor_succ]
    set e := Real.exp (-((x : ℝ) ^ 2 / 2))
    set N := Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
    have hN0 : N ≠ 0 := (sqrt_factorial_mul_sqrt_pi_pos m).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have _ : Real.sqrt ((m : ℝ) + 1 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (1 + (m : ℝ)) * Real.sqrt (1 + (m : ℝ)) = 1 + (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    field_simp
    ring_nf
    ring_nf at hrec
    push_cast
    linear_combination e * hrec - e * aeval (x * Real.sqrt 2) (hermite m) * hsq

/-- *Derivative ladder relation.* Differentiating $`\psi_n` mixes the neighbouring modes:
$`\psi_n' = \sqrt{n/2}\cdot\psi_{n-1} - \sqrt{(n+1)/2}\cdot\psi_{n+1}`. -/
theorem hasDerivAt_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunction n)
      (Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
        - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x) x := by
  have hP : HasDerivAt (fun x : ℝ => aeval (x * Real.sqrt 2) (hermite n))
      (aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2) x := by
    have h := (Polynomial.hasDerivAt_aeval (hermite n) (x * Real.sqrt 2)).comp x
      ((hasDerivAt_id x).mul_const (Real.sqrt 2))
    simpa only [Function.comp_def, one_mul, id_eq] using h
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    simpa only [mul_comm] using hasDerivAt_exp_neg_sq_div_two x
  -- The derivative value from the product rule is `√2·H'ₙ(x√2)·e/N - x·ψₙ`. The first term is the
  -- lower mode `√(2n)·ψ_{n-1}` (`sqrt_two_mul_aeval_derivative_hermite`) and `x·ψₙ` is the position
  -- relation (`mul_hermiteFunction`), so the whole collapses to the claimed combination by algebra,
  -- using `√(2n) = 2·√(n/2)` (`two_mul_sqrt_half`).
  have key :
      (aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2 * Real.exp (-(x ^ 2 / 2))
          + aeval (x * Real.sqrt 2) (hermite n) * (-x * Real.exp (-(x ^ 2 / 2))))
          / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
        = Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
          - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x := by
    have henv := sqrt_two_mul_aeval_derivative_hermite n x
    have hψ := hermiteFunction_def n x
    have h2 := two_mul_sqrt_half (n : ℝ)
    linear_combination henv + x * hψ - mul_hermiteFunction n x - hermiteFunction (n - 1) x * h2
  have hfun : hermiteFunction n
      = fun x => aeval (x * Real.sqrt 2) (hermite n) * Real.exp (-(x ^ 2 / 2))
          / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    funext y; exact hermiteFunction_def n y
  rw [hfun]
  exact key ▸ (hP.mul hE).div_const (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))

/-- The {name}`deriv` form of {name}`hasDerivAt_hermiteFunction`. -/
@[simp, grind =]
theorem deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    deriv (hermiteFunction n) x =
      Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
        - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x :=
  (hasDerivAt_hermiteFunction n x).deriv

/-- *Annihilation identity.* The combination $`x\cdot\psi_n + \psi_n' = \sqrt{2n}\cdot\psi_{n-1}`;
this is the ladder operator $`a = (x + d/dx)/\sqrt{2}` acting as
$`a \psi_n = \sqrt{n}\cdot\psi_{n-1}`. -/
@[grind =]
theorem mul_add_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x + deriv (hermiteFunction n) x
      = Real.sqrt (2 * (n : ℝ)) * hermiteFunction (n - 1) x := by
  rw [mul_hermiteFunction, deriv_hermiteFunction, ← two_mul_sqrt_half (n : ℝ)]
  ring

/-- *Creation identity.* The combination $`x\cdot\psi_n - \psi_n' = \sqrt{2(n+1)}\cdot\psi_{n+1}`;
this is the ladder operator $`a^\dagger = (x - d/dx)/\sqrt{2}` acting as
$`a^\dagger \psi_n = \sqrt{n+1}\cdot\psi_{n+1}`. -/
@[grind =]
theorem mul_sub_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x - deriv (hermiteFunction n) x
      = Real.sqrt (2 * ((n : ℝ) + 1)) * hermiteFunction (n + 1) x := by
  rw [mul_hermiteFunction, deriv_hermiteFunction, ← two_mul_sqrt_half ((n : ℝ) + 1)]
  ring

/-- *The Christoffel–Darboux formula for the Hermite functions* (Anderson–Guionnet–Zeitouni, Lemma
3.2.7):
$`(x - y) \sum_{k<n} \psi_k(x) \psi_k(y) = \sqrt{n / 2} (\psi_n(x) \psi_{n-1}(y) - \psi_{n-1}(x) \psi_n(y))`.
-/
theorem sub_mul_sum_hermiteFunction_mul (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range n, hermiteFunction k x * hermiteFunction k y =
      Real.sqrt ((n : ℝ) / 2) * (hermiteFunction n x * hermiteFunction (n - 1) y -
        hermiteFunction (n - 1) x * hermiteFunction n y) := by
  rcases n with _ | n
  · simp
  have h := christoffelDarboux_of_recurrence hermiteFunction (fun k ↦ Real.sqrt ((k : ℝ) / 2))
    (fun _ ↦ 0) (fun _ ↦ 1) (by simp)
    (fun k z ↦ by push_cast; linear_combination -mul_hermiteFunction k z) n x y
  simpa using h

end TauCeti
