/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.FieldTheory.Minpoly.Dvd
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal polynomials of algebraic integers

An algebraic integer $`x` of a number field $`K` has a minimal polynomial over $`\mathbb{Z}`, as an
element of $`\mathcal{O} K`, and a minimal polynomial over $`\mathbb{Q}`, as an element of $`K`.
Since $`\mathbb{Z}` is integrally closed, the second is the first with its coefficients cast to
$`\mathbb{Q}`.

## Main results

* {forward}`NumberField.RingOfIntegers.minpoly_rat_coe`:
  {lean}`∀ (K : Type) [Field K] [NumberField K] (x : NumberField.RingOfIntegers K), minpoly ℚ (x : K) = (minpoly ℤ x).map (algebraMap ℤ ℚ)`.
* {forward}`NumberField.mem_roots_map_minpoly_iff`: the roots in $`\mathbb{C}` of the minimal
  polynomial over $`\mathbb{Q}` of $`x : K` are the values of $`x` at the complex embeddings of
  $`K`.
* {forward}`TauCeti.NumberField.minpoly_int_eq_of_aeval_eq_zero`: a root of
  $`\operatorname{minpoly}(\mathbb{Q}, x)` in a nontrivial $`\mathbb{Q}`-algebra has the same
  minimal polynomial over $`\mathbb{Z}` as $`x`.
* {forward}`TauCeti.NumberField.minpoly_two_mul_sub_one_of_minpoly_eq_X_sq_sub_X_add`: an algebraic
  integer $`\omega` with minimal polynomial $`X^2 - X + c` has $`2\omega - 1` with minimal
  polynomial $`X^2 - (1 - 4c)`.
* {forward}`TauCeti.NumberField.minpoly_int_eq_X_pow_sub_C`: the minimal polynomial of an $`n`-th
  root of a squarefree non-unit $`m` is $`X^n - m`.
* {forward}`TauCeti.NumberField.adjoin_rat_eq_top_of_pow_eq`: such a root generates a field of
  degree $`n`.
-/

public section

open scoped NumberField

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

/-- The minimal polynomial over $`\mathbb{Q}` of an algebraic integer {lean}`x`, viewed in
{lean}`K`, is its minimal polynomial over $`\mathbb{Z}` with the coefficients cast to $`\mathbb{Q}`.
-/
theorem minpoly_rat_coe (x : 𝓞 K) :
    minpoly ℚ (x : K) = (minpoly ℤ x).map (algebraMap ℤ ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.isIntegral_coe, minpoly_coe]

end NumberField.RingOfIntegers

namespace NumberField

open Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- The roots in $`\mathbb{C}` of the minimal polynomial over $`\mathbb{Q}` of an element of a
number field are the values of that element at the complex embeddings. -/
theorem mem_roots_map_minpoly_iff (x : K) (z : ℂ) :
    z ∈ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots ↔ ∃ φ : K →+* ℂ, φ x = z := by
  have hx : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  have hne : (minpoly ℚ x).map (algebraMap ℚ ℂ) ≠ 0 := ((minpoly.monic hx).map _).ne_zero
  rw [mem_roots hne, IsRoot.def, eval_map, ← aeval_def]
  have h := Set.ext_iff.mp (Embeddings.range_eval_eq_rootSet_minpoly K ℂ x) z
  rw [Set.mem_range, mem_rootSet_of_ne (minpoly.ne_zero hx)] at h
  exact h.symm

end NumberField

namespace TauCeti.NumberField

open Polynomial

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

section RingTarget

variable {M : Type*} [Ring M] [Algebra ℚ M]

/-- In any $`\mathbb{Q}`-algebra, $`\operatorname{minpoly}(\mathbb{Q}, \theta)` and
{lean}`minpoly ℤ θ` take the same value at every element. -/
theorem aeval_minpoly_rat_eq_aeval_minpoly_int (β : M) :
    aeval β (minpoly ℚ (θ : K)) = aeval β (minpoly ℤ θ) := by
  rw [_root_.NumberField.RingOfIntegers.minpoly_rat_coe, aeval_map_algebraMap]

/-- A root of $`\operatorname{minpoly}(\mathbb{Q}, \theta)` in a $`\mathbb{Q}`-algebra is an
algebraic integer. -/
theorem isIntegral_of_aeval_eq_zero {β : M}
    (hβ : aeval β (minpoly ℚ (θ : K)) = 0) : IsIntegral ℤ β :=
  ⟨minpoly ℤ θ, minpoly.monic θ.isIntegral, by
    rwa [aeval_minpoly_rat_eq_aeval_minpoly_int] at hβ⟩

/-- A root of $`\operatorname{minpoly}(\mathbb{Q}, \theta)` in a nontrivial $`\mathbb{Q}`-algebra
has the same minimal polynomial over $`\mathbb{Z}` as {lean}`θ`. -/
theorem minpoly_int_eq_of_aeval_eq_zero [Nontrivial M] {β : M}
    (hβ : aeval β (minpoly ℚ (θ : K)) = 0) : minpoly ℤ β = minpoly ℤ θ := by
  have hQ := (minpoly.eq_iff_aeval_minpoly_eq_zero (IsIntegral.of_finite ℚ (θ : K))).mpr hβ
  refine (minpoly.unique' ℤ β (minpoly.monic θ.isIntegral)
    ((aeval_minpoly_rat_eq_aeval_minpoly_int β).symm.trans hβ) fun q hq => ?_).symm
  -- A nonzero integer polynomial vanishing at `β` stays nonzero over `ℚ`, so its degree is at
  -- least that of `minpoly ℚ β = minpoly ℚ θ`, which is the degree of `minpoly ℤ θ`.
  refine or_iff_not_imp_left.mpr fun hq0 hqβ => hq.not_ge ?_
  have hinj := (algebraMap ℤ ℚ).injective_int
  rw [← degree_map_eq_of_injective hinj, ← degree_map_eq_of_injective hinj,
    ← _root_.NumberField.RingOfIntegers.minpoly_rat_coe, hQ]
  exact minpoly.degree_le_of_ne_zero ℚ β ((Polynomial.map_ne_zero_iff hinj).mpr hq0)
    (by rwa [aeval_map_algebraMap])

end RingTarget

/-- For an algebraic integer {lean}`ω` with minimal polynomial $`X^2 - X + c` over $`\mathbb{Z}`,
the element $`2\omega - 1` is a square root of $`1 - 4c`: its minimal polynomial over $`\mathbb{Z}`
is $`X^2 - (1 - 4c)`. This converts the half-integer presentation of a quadratic field back into the
radicand presentation. -/
theorem minpoly_two_mul_sub_one_of_minpoly_eq_X_sq_sub_X_add {ω : 𝓞 K} {c : ℤ}
    (hmin : minpoly ℤ ω = X ^ 2 - X + C c) :
    minpoly ℤ (2 * ω - 1) = X ^ 2 - C (1 - 4 * c) := by
  -- Scaling the roots of `X² - X + c` by `2` gives the minimal polynomial `X² - 2X + 4c` of `2ω`.
  have hscale : minpoly ℤ ((2 : ℤ) • ω) = X ^ 2 - C 2 * X + C (4 * c) := by
    rw [IsIntegrallyClosed.minpoly_smul two_ne_zero ω.isIntegral, hmin]
    ext i
    have hdeg : (X ^ 2 - X + C c : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [coeff_scaleRoots, hdeg]
    rcases i with _ | _ | _ | i <;> simp [coeff_X, coeff_C, -eq_intCast]
    ring
  -- Over `ℚ`, subtracting `1` composes the minimal polynomial with `X + 1`; the coefficient map
  -- `ℤ → ℚ` is injective.
  have hcoe : ((2 * ω - 1 : 𝓞 K) : K) = (((2 : ℤ) • ω : 𝓞 K) : K) - algebraMap ℚ K 1 := by simp
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← _root_.NumberField.RingOfIntegers.minpoly_rat_coe, hcoe, minpoly.sub_algebraMap,
    _root_.NumberField.RingOfIntegers.minpoly_rat_coe, hscale]
  simp
  ring

section Radical

variable {m : ℤ} {n : ℕ}

/-- An integer that is an {lean}`n`-th power of an algebraic integer, but not a unit, forces
$`n \ne 0`. -/
private theorem ne_zero_of_pow_eq (hθ : θ ^ n = m) (hu : ¬ IsUnit m) : n ≠ 0 := by
  rintro rfl
  have h1 : m = 1 := by exact_mod_cast hθ.symm.trans (pow_zero θ)
  exact hu (h1 ▸ isUnit_one)

/-- *The minimal polynomial of a radical.* If an algebraic integer {lean}`θ` is an {lean}`n`-th root
of a squarefree integer {lean}`m` that is not a unit, then its minimal polynomial over $`\mathbb{Z}`
is $`X^n - m`. -/
theorem minpoly_int_eq_X_pow_sub_C (hθ : θ ^ n = m) (hm : Squarefree m) (hu : ¬ IsUnit m) :
    minpoly ℤ θ = X ^ n - C m := by
  have hn := ne_zero_of_pow_eq hθ hu
  have haeval : aeval θ (X ^ n - C m) = 0 := by simp [hθ]
  exact ((monic_X_pow_sub_C m hn).eq_minpoly_of_irreducible_of_aeval_eq_zero
    (irreducible_X_pow_sub_C_of_squarefree hm hu hn) haeval).symm

/-- *A radical of full degree generates the field.* In a number field of degree {lean}`n`, an
algebraic integer whose {lean}`n`-th power is a squarefree non-unit integer generates the field over
$`\mathbb{Q}`. -/
theorem adjoin_rat_eq_top_of_pow_eq (hK : Module.finrank ℚ K = n) (hθ : θ ^ n = m)
    (hm : Squarefree m) (hu : ¬ IsUnit m) : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hdeg : (minpoly ℚ (θ : K)).natDegree = n := by
    rw [_root_.NumberField.RingOfIntegers.minpoly_rat_coe, minpoly_int_eq_X_pow_sub_C hθ hm hu]
    simpa using natDegree_X_pow_sub_C (a := (m : ℚ))
  exact (TauCeti.Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq _).mpr
    (hdeg.trans hK.symm)

end Radical

end TauCeti.NumberField
