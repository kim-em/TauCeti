/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.RingTheory.Norm.Quadratic
import Mathlib.RingTheory.Valuation.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit norms of a quadratic extension in an integral basis

Let $`L/K` be a quadratic extension of nonarchimedean local fields, and let $`(1, \omega)` be a
basis of the ring of integers $`\mathcal{O}[L]` over $`\mathcal{O}[K]`. Put
$`T = \operatorname{Tr}(\omega)` and $`N = N(\omega)`. Both lie in $`\mathcal{O}[K]`, and the norm
of $`X + Y \omega` is the binary form $`X^2 + T X Y + N Y^2`. This file shows that the elements of
$`K` of valuation zero that are norms from $`L` are exactly the elements

```
u² (1 + T t + N t²)    and    u² (N + T t + t²),    u ∈ 𝒪[K]ˣ, t ∈ 𝒪[K]
```

of valuation zero: they are the norms of $`u + u t \omega` and of $`u t + u \omega`, and every norm
of valuation zero is the norm of a unit of $`\mathcal{O}[L]` one of whose two coordinates is a unit.

The basis must be a basis of the maximal order $`\mathcal{O}[L]`, not of a suborder such as
$`\mathcal{O}[K][\sqrt{a}]`, which in residue characteristic two is in general strictly smaller. The
theorem holds in every residue characteristic and for ramified and unramified $`L/K` alike. It
reduces the unit part of the norm group of $`L/K` to the unit values of one binary quadratic form
over $`\mathcal{O}[K]`, which is how the norm index of a quadratic extension is computed by hand.
For a uniformizer $`a` the Eisenstein basis $`(1, \sqrt{a})` has $`T = 0` and $`N = -a`, and the
first family is the description $`u^2 (1 - a t^2)` of
{name (scope := "TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Uniformizer")}`TauCeti.mem_quadraticNormSubgroup_iff_of_isUniformizer`.

The generators of such bases are typically of the form $`(x - b)/s` for a square root $`x \notin K`
of $`a \in K`. When $`2b = s t` and $`b^2 - a = s^2 c` with $`t, c \in \mathcal{O}[K]`, this element
is integral, with trace $`-t` and norm $`c`.

## Main results

* {forward}`TauCeti.exists_integerRing_eq_div_of_sq_eq`: the element $`(x - b)/s` above lies in
  $`\mathcal{O}[L]`, with trace $`-t` and norm $`c`.
* {forward}`Module.Basis.exists_norm_eq_iff_of_integerRing`: the unit norms are exactly the two
  families above.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
* J.-P. Serre, _Local Fields_, Chapter V, §3.
-/

public section

open ValuativeRel IsLocalRing TauCeti

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L] [Algebra.IsQuadraticExtension K L]

open Polynomial in
/-- If $`x \notin K` is a square root of {lean}`a`, $`2b = s t` and $`b^2 - a = s^2 c` with
$`t, c \in \mathcal{O}[K]`, then $`(x - b)/s` lies in $`\mathcal{O}[L]`, with trace $`-t` and norm
{lean}`c`. -/
theorem exists_integerRing_eq_div_of_sq_eq {x : L} {a b s : K} {t c : 𝒪[K]}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L a)
    (ht : 2 * b = s * t) (hbc : b ^ 2 - a = s ^ 2 * c) :
    ∃ ω : 𝒪[L], (ω : L) = (x - algebraMap K L b) / algebraMap K L s ∧
      Algebra.trace K L (ω : L) = -(t : K) ∧ Algebra.norm K (ω : L) = c := by
  have hs : s ≠ 0 := by
    rintro rfl
    have hab : a = b ^ 2 := by linear_combination -hbc
    rw [hab, map_pow] at hx2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx2 with h | h
    · exact hx ⟨b, h.symm⟩
    · exact hx ⟨-b, by rw [map_neg, h]⟩
  set y := (x - algebraMap K L b) / algebraMap K L s
  have hy : y = algebraMap K L (-b / s) + algebraMap K L s⁻¹ * x := by
    simp only [y, map_div₀, map_neg, map_inv₀]
    ring
  have htr : Algebra.trace K L y = -(t : K) := by
    rw [hy, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
    field_simp
    linear_combination -ht
  have hn : Algebra.norm K y = c := by
    rw [hy, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
    field_simp
    linear_combination hbc
  -- `y` is a root of the monic polynomial `X² + t X + c` over `𝒪[K]`.
  have hint : IsIntegral 𝒪[K] y := by
    refine ⟨X ^ 2 + C t * X + C c, ?_, ?_⟩
    · rw [add_assoc]
      exact monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))
    · have hsq := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K y
      rw [htr, hn, Algebra.smul_def] at hsq
      simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X,
        IsScalarTower.algebraMap_apply 𝒪[K] K L, Algebra.algebraMap_ofSubsemiring_apply]
      rw [map_neg] at hsq
      linear_combination hsq
  exact ⟨⟨y, (Valuation.integer.integers (valuation L)).mem_of_integral hint.tower_top⟩,
    rfl, htr, hn⟩

end TauCeti

namespace Module.Basis

/-- Dividing a binary form by the square of a unit coordinate {lean}`u`: the value
$`p u^2 + T u y + q y^2` is $`u^2 (p + T t + q t^2)` for $`t = y u^{-1}`. -/
private lemma unit_sq_mul {R : Type*} [CommRing R] (u : Rˣ) (p q T y : R) :
    p * u ^ 2 + T * u * y + q * y ^ 2 = u ^ 2 * (p + T * (y * ↑u⁻¹) + q * (y * ↑u⁻¹) ^ 2) := by
  linear_combination (-(T * u * y) - q * y ^ 2 * (u * ↑u⁻¹ + 1)) * u.mul_inv

/-- A unit value of the binary form $`x^2 + x y T + y^2 N` over a local ring lies in one of the
families $`u^2 (1 + T t + N t^2)` and $`u^2 (N + T t + t^2)`. One of {lean}`x` and {lean}`y` is a
unit, since otherwise the value lies in the maximal ideal, and dividing by its square gives the
family. -/
private lemma exists_eq_of_isUnit_normForm {R : Type*} [CommRing R] [IsLocalRing R] {x y : R}
    (T N : R) (h : IsUnit (x ^ 2 + x * y * T + y ^ 2 * N)) :
    ∃ (u : Rˣ) (t : R), x ^ 2 + x * y * T + y ^ 2 * N = u ^ 2 * (1 + T * t + N * t ^ 2) ∨
      x ^ 2 + x * y * T + y ^ 2 * N = u ^ 2 * (N + T * t + t ^ 2) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    exact ⟨u, y * ↑u⁻¹, Or.inl (by linear_combination unit_sq_mul u 1 N T y)⟩
  by_cases hy : IsUnit y
  · obtain ⟨u, rfl⟩ := hy
    exact ⟨u, x * ↑u⁻¹, Or.inr (by linear_combination unit_sq_mul u N 1 T x)⟩
  refine absurd h ((mem_maximalIdeal _).mp ?_)
  rw [show x ^ 2 + x * y * T + y ^ 2 * N = x * (x + y * T) + y * (y * N) by ring]
  exact add_mem (Ideal.mul_mem_right _ _ ((mem_maximalIdeal x).mpr hx))
    (Ideal.mul_mem_right _ _ ((mem_maximalIdeal y).mpr hy))

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- *Unit norms in an integral basis* (O'Meara §63A). Let {lean}`B` be a basis of $`\mathcal{O}[L]`
over $`\mathcal{O}[K]` with {lean}`B 0 = 1`, and write $`\omega = B 1`,
$`T = \operatorname{Tr}(\omega)` and $`N = N(\omega)`. An element {lean}`b` of {lean}`K` of
valuation zero is a norm from {lean}`L` exactly when $`b = u^2 (1 + T t + N t^2)` or
$`b = u^2 (N + T t + t^2)` for a unit $`u` and an element $`t` of $`\mathcal{O}[K]`. -/
theorem exists_norm_eq_iff_of_integerRing (B : Module.Basis (Fin 2) 𝒪[K] 𝒪[L])
    (hB : B 0 = 1) {b : K} (hb : valuation K b = 1) :
    (∃ z : L, Algebra.norm K z = b) ↔
      ∃ (u : 𝒪[K]ˣ) (t : 𝒪[K]),
        b = (u : K) ^ 2 * (1 + Algebra.trace K L (B 1 : L) * t +
          Algebra.norm K (B 1 : L) * (t : K) ^ 2) ∨
        b = (u : K) ^ 2 * (Algebra.norm K (B 1 : L) + Algebra.trace K L (B 1 : L) * t +
          (t : K) ^ 2) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  -- Work with the trace `T` and norm `N` of `ω` in `𝒪[K]`.
  simp only [← coe_trace_integerRing, ← coe_norm_integerRing]
  set T := Algebra.trace 𝒪[K] 𝒪[L] (B 1)
  set N := Algebra.norm 𝒪[K] (B 1)
  constructor
  · rintro ⟨z, rfl⟩
    -- A norm of valuation zero is the norm of a unit `w` of `𝒪[L]`.
    obtain ⟨w, rfl, hunit⟩ := exists_integerRing_eq_and_isUnit_norm hb
    rw [← coe_norm_integerRing]
    rw [B.norm_eq_of_apply_zero_eq_one hB w] at hunit ⊢
    obtain ⟨u, t, h | h⟩ := exists_eq_of_isUnit_normForm T N hunit
    exacts [⟨u, t, Or.inl (by exact_mod_cast h)⟩, ⟨u, t, Or.inr (by exact_mod_cast h)⟩]
  · -- The norms of `u + u t ω` and of `u t + u ω`.
    have hnorm (v : Fin 2 → 𝒪[K]) : Algebra.norm K (B.equivFun.symm v : L) =
        ((v 0 ^ 2 + v 0 * v 1 * T + v 1 ^ 2 * N : 𝒪[K]) : K) := by
      rw [← coe_norm_integerRing, B.norm_eq_of_apply_zero_eq_one hB]
      simp only [← B.equivFun_apply, LinearEquiv.apply_symm_apply, T, N]
    rintro ⟨u, t, rfl | rfl⟩
    exacts [⟨B.equivFun.symm ![(u : 𝒪[K]), u * t], by rw [hnorm]; push_cast; ring⟩,
      ⟨B.equivFun.symm ![u * t, (u : 𝒪[K])], by rw [hnorm]; push_cast; ring⟩]

end Module.Basis
