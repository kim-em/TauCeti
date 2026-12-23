/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Analysis.MvPolynomial.MahlerMeasure.ChangeOfVariables
import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Jensen
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mahler measure of a polynomial with integer coefficients

A nonzero polynomial $`P \in \mathbb{Z}[x_i : i \in \sigma]`, $`\sigma` finite, has Mahler measure
$`M(P) \ge 1`, that is logarithmic Mahler measure $`m(P) \ge 0`. This is the several-variable form
of the bound $`M(f) \ge |a_d| \ge 1` for a nonzero $`f \in \mathbb{Z}[X]`, and the reason the Mahler
measures of integer polynomials are bounded away from $`0`.

The proof is by induction on the number of variables. With no variables, $`P` is a constant integer
$`c` and $`m(P) = \log |c|`, which is $`\ge 0` for $`c \ne 0` and $`0` for $`c = 0`. With the
variables {forward_lean}`Option τ`, the leading coefficient $`c` of $`P` in
$`x_{\operatorname{none}}` is an integer polynomial in the variables $`\tau`, so $`0 \le m(c)` by
induction, and $`m(c) \le m(P)` by the integrated form of Jensen's formula. A finite type of
variables is brought to one of these two forms by a bijective renaming, which does not change $`m`.

## Main results

* {forward}`MvPolynomial.logMahlerMeasure_map_int_nonneg`: $`0 \le m(P)` for every
  $`P \in \mathbb{Z}[x_i : i \in \sigma]`.
* {forward}`MvPolynomial.one_le_mahlerMeasure_map_int`: $`1 \le M(P)` for every nonzero
  $`P \in \mathbb{Z}[x_i : i \in \sigma]`.

## References

* F. Brunault, W. Zudilin, _Many Variations of Mahler Measures_, Cambridge University Press,
  2020, Exercise 3.3, p. 35.
-/

public section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- The logarithmic Mahler measure of a polynomial with integer coefficients is nonnegative. For
$`P = 0` it is $`0`. -/
theorem logMahlerMeasure_map_int_nonneg (P : MvPolynomial σ ℤ) :
    0 ≤ logMahlerMeasure (map (Int.castRingHom ℂ) P) := by
  revert P
  refine Fintype.induction_empty_option (P := fun σ _ ↦ ∀ P : MvPolynomial σ ℤ,
    0 ≤ logMahlerMeasure (map (Int.castRingHom ℂ) P)) ?_ ?_ ?_ σ
  · -- A bijective renaming of the variables does not change `m`.
    intro α β _ e ih P
    let := Fintype.ofEquiv β e.symm
    have h := ih (rename e.symm P)
    rwa [← logMahlerMeasure_rename e.injective, ← map_rename, rename_rename, e.self_comp_symm,
      rename_id_apply] at h
  · -- With no variables, `P` is a constant integer `c` and `m(P) = log |c|`.
    intro P
    rw [P.eq_C_of_isEmpty, map_C, logMahlerMeasure_C, eq_intCast, Complex.norm_intCast,
      Real.log_abs]
    exact Real.log_intCast_nonneg _
  · -- With the variables `Option α`, compare with the leading coefficient in `x_none`.
    intro α _ ih P
    have hinj : Function.Injective (map (Int.castRingHom ℂ) : MvPolynomial α ℤ → _) :=
      map_injective _ (Int.castRingHom ℂ).injective_int
    calc 0 ≤ logMahlerMeasure (map (Int.castRingHom ℂ) (optionEquivLeft ℤ α P).leadingCoeff) :=
          ih _
      _ = logMahlerMeasure (optionEquivLeft ℂ α (map (Int.castRingHom ℂ) P)).leadingCoeff := by
          rw [optionEquivLeft_map, Polynomial.leadingCoeff_map_of_injective hinj]
      _ ≤ logMahlerMeasure (map (Int.castRingHom ℂ) P) := logMahlerMeasure_leadingCoeff_le _

/-- *Integer polynomials* (Brunault–Zudilin, Exercise 3.3, p. 35): a nonzero polynomial with
integer coefficients has Mahler measure at least $`1`. -/
theorem one_le_mahlerMeasure_map_int {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    1 ≤ mahlerMeasure (map (Int.castRingHom ℂ) P) := by
  have hP' : map (Int.castRingHom ℂ) P ≠ 0 := by
    rwa [Ne, ← map_zero (map (Int.castRingHom ℂ)),
      (map_injective _ (Int.castRingHom ℂ).injective_int).eq_iff]
  rw [mahlerMeasure_of_ne_zero hP']
  exact Real.one_le_exp (logMahlerMeasure_map_int_nonneg P)

end MvPolynomial
