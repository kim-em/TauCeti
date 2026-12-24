/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonality of the sine system on $`[0, \pi]`

The functions $`\theta \mapsto \sin(k \theta)`, for $`k` a positive natural number, are pairwise
orthogonal on the interval $`[0, \pi]`, each of square norm $`\pi / 2`:

$`\int_0^\pi \sin(m \theta) \cdot \sin(n \theta)\, d\theta = (\pi / 2) \cdot \delta_{mn}`.

This file proves that identity for all integer frequencies, where the sign-reversed mode $`-m`
contributes a second Kronecker delta, and its normalized form, in which the system
$`\sqrt{2/\pi} \cdot \sin (k \cdot)` is orthonormal. The key computation is the single-mode integral
$`\int_0^\pi \cos(k \theta)\, d\theta = 0` for a nonzero integer $`k`, combined with the
product-to-sum identity $`2 \sin x \sin y = \cos(x - y) - \cos(x + y)`. The affine substitution
$`\theta = \pi (t - a) / (b - a)` carries the orthogonality to the Dirichlet sine modes
$`\sin (k \pi (t - a) / (b - a))` of any interval $`[a, b]`, whose products are the separated
Dirichlet eigenfunctions of a box.

The cosine counterpart is recorded in the Chebyshev vocabulary, as
{name (scope := "TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer")}`TauCeti.integral_chebyshevCosine_mul_chebyshevCosine_eq_ite`
({module -checked}`TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer`),
whose single-mode integrals are read off {forward}`TauCeti.integral_cos_int_mul` below. The two
families are stated separately because the sine system has square norm $`\pi / 2` in _every_ degree,
while the degree-$`0` cosine mode has square norm $`\pi`.

## Main results

* {forward}`TauCeti.integral_cos_int_mul`: $`\int_0^\pi \cos(k \theta)\, d\theta` is $`\pi` when the
  integer $`k` is zero and $`0` otherwise.
* {forward}`TauCeti.integral_sin_int_mul_mul_sin_int_mul`: the orthogonality relation
  $`\int_0^\pi \sin(m \theta) \sin(n \theta)\, d\theta = (\pi / 2) \cdot (\delta_{m,n} - \delta_{m,-n})`
  for all integers $`m` and $`n`.
* {forward}`TauCeti.integral_sin_int_mul_sq` and {forward}`TauCeti.integral_cos_int_mul_sq`:
  $`\int_0^\pi \sin(k \theta)^2\, d\theta` and $`\int_0^\pi \cos(k \theta)^2\, d\theta` are both
  $`\pi / 2` for a nonzero integer $`k`.
* {forward}`TauCeti.integral_sin_succ_mul_sin_succ`: the same relation indexed by the positive
  frequencies $`m + 1`, where the right-hand side is a plain Kronecker delta, and
  {forward}`TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ`, its normalized restatement
  $`(2/\pi) \int_0^\pi \sin((m+1) \theta) \sin((n+1) \theta)\, d\theta = \delta_{mn}`, to which the
  character orthonormality of $`\operatorname{SU}(2)` reduces
  ({module -checked}`TauCeti.RepresentationTheory.SU2.Weyl.Orthogonality`).
* {forward}`TauCeti.integral_sin_mul_sin_eq_zero_of_ne`: the orthogonality transported to an
  arbitrary interval $`[a, b]`, for its Dirichlet modes $`\sin (k \pi (t - a) / (b - a))` with
  distinct $`k`.

## References

The sine system on $`[0, \pi]` is the classical Fourier sine basis; see for instance
E. M. Stein, R. Shakarchi, _Fourier Analysis: An Introduction_, Princeton (2003), Chapter 2.
-/

public section

namespace TauCeti

/-- $`\int_0^\pi \cos(k \theta)\, d\theta` for an integer {lean}`k`: it is $`\pi` in degree $`0`,
and vanishes otherwise. -/
theorem integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · simp [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0),
      Real.sin_int_mul_pi]

/-- *Orthogonality of the sine system on $`[0, \pi]`.* For integers {lean}`m` and {lean}`n`,
$`\int_0^\pi \sin(m \theta) \sin(n \theta)\, d\theta = (\pi / 2) \cdot (\delta_{m,n} - \delta_{m,-n})`.

Since $`\theta \mapsto \sin(k \theta)` is odd in $`k`, the frequencies {lean}`m` and $`-m` give the
same mode up to sign; for $`m = n = 0` the two Kronecker deltas cancel, matching the identically
vanishing integrand. -/
theorem integral_sin_int_mul_mul_sin_int_mul (m n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = (if m = n then Real.pi / 2 else 0) - if m = -n then Real.pi / 2 else 0 := by
  -- Product to sum: `2 sin (m θ) sin (n θ) = cos ((m - n) θ) - cos ((m + n) θ)`.
  have hprod (θ : ℝ) : Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = Real.cos (((m - n : ℤ) : ℝ) * θ) / 2 - Real.cos (((m + n : ℤ) : ℝ) * θ) / 2 := by
    push_cast
    rw [sub_mul, add_mul, ← sub_div, ← Real.two_mul_sin_mul_sin]
    ring
  simp only [hprod]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul, integral_cos_int_mul]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

/-- $`\int_0^\pi \sin(k \theta)^2\, d\theta = \pi / 2` for a nonzero integer {lean}`k`: the square
norm of a nonzero sine mode on $`[0, \pi]`, the diagonal case of
{name}`TauCeti.integral_sin_int_mul_mul_sin_int_mul`. -/
theorem integral_sin_int_mul_sq {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((k : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  simp_rw [sq]
  rw [integral_sin_int_mul_mul_sin_int_mul, ite_eq_left rfl, ite_eq_right (by omega), sub_zero]

/-- $`\int_0^\pi \cos(k \theta)^2\, d\theta = \pi / 2` for a nonzero integer {lean}`k`: the square
norm of a nonzero cosine mode on $`[0, \pi]`, obtained from {name}`TauCeti.integral_sin_int_mul_sq`
since $`\cos^2 = 1 - \sin^2`. -/
theorem integral_cos_int_mul_sq {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  simp_rw [Real.cos_sq']
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_sin_int_mul_sq hk]
  simp
  ring

/-- The sine system indexed by its positive frequencies $`m + 1`, where the sign-reversed mode of
{name}`TauCeti.integral_sin_int_mul_mul_sin_int_mul` is out of range and the right-hand side is a
plain Kronecker delta:
$`\int_0^\pi \sin((m+1) \theta) \sin((n+1) \theta)\, d\theta = (\pi / 2) \cdot \delta_{mn}`. -/
theorem integral_sin_succ_mul_sin_succ (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then Real.pi / 2 else 0 := by
  have h := integral_sin_int_mul_mul_sin_int_mul (m + 1) (n + 1)
  push_cast at h
  rw [h, ite_eq_right (by omega : ¬((m : ℤ) + 1 = -((n : ℤ) + 1))), sub_zero]
  exact if_congr (by omega) rfl rfl

/-- *The sine system, normalized.* With the $`2/\pi` normalization the family
$`\sqrt{2/\pi} \cdot \sin ((m+1) \cdot)` is orthonormal on $`[0, \pi]`:
$`(2/\pi) \int_0^\pi \sin((m+1) \theta) \sin((n+1) \theta)\, d\theta = \delta_{mn}`.

This is the form the character orthonormality of $`\operatorname{SU}(2)` reduces to, and
{name (scope := "TauCeti.RepresentationTheory.SU2.Weyl.Orthogonality")}`TauCeti.SU2.character_symPower_orthonormal_torusExp`
({module -checked}`TauCeti.RepresentationTheory.SU2.Weyl.Orthogonality`) is proved by rewriting with
it. -/
theorem two_div_pi_mul_integral_sin_succ_mul_sin_succ (m n : ℕ) :
    2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then 1 else 0 := by
  rw [integral_sin_succ_mul_sin_succ]
  split_ifs <;> simp [field]

/-- *Orthogonality of the Dirichlet sine modes of an interval.* For distinct natural numbers
{lean}`k` and {lean}`l`, the modes $`\sin (k \pi (t - a) / (b - a))` and
$`\sin (l \pi (t - a) / (b - a))`, which vanish at both ends of $`[a, b]`, are orthogonal on it. The
substitution $`\theta = \pi (t - a) / (b - a)` reduces this to
{name}`TauCeti.integral_sin_int_mul_mul_sin_int_mul` on $`[0, \pi]`. -/
theorem integral_sin_mul_sin_eq_zero_of_ne (a b : ℝ) {k l : ℕ} (hkl : k ≠ l) :
    ∫ t in a..b, Real.sin ((k * Real.pi / (b - a)) * (t - a)) *
      Real.sin ((l * Real.pi / (b - a)) * (t - a)) = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · exact intervalIntegral.integral_same
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : Real.pi / (b - a) ≠ 0 := div_ne_zero Real.pi_ne_zero hba
  have h := intervalIntegral.integral_comp_mul_sub
    (fun θ ↦ Real.sin (((k : ℤ) : ℝ) * θ) * Real.sin (((l : ℤ) : ℝ) * θ)) hc
    (Real.pi / (b - a) * a) (a := a) (b := b)
  have hb : Real.pi / (b - a) * b - Real.pi / (b - a) * a = Real.pi := by
    field_simp
  have h1 : (k : ℤ) ≠ l := by exact_mod_cast hkl
  have h2 : (k : ℤ) ≠ -l := by omega
  rw [sub_self, hb, integral_sin_int_mul_mul_sin_int_mul] at h
  simp only [h1, h2, ↓reduceIte, sub_self, smul_zero] at h
  rw [← h]
  congr 1 with t
  push_cast
  ring_nf

end TauCeti
