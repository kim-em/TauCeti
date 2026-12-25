/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Hurwitz class numbers

The Hurwitz class number $`H(D)` of a natural number $`D` counts the positive-definite integral
binary quadratic forms $`a x^2 + b x y + c y^2` of discriminant $`b^2 - 4 a c = -D` up to
$`\operatorname{SL}_2(\mathbb{Z})`-equivalence, where the classes of the multiples of $`x^2 + y^2`
count with weight $`1/2` and those of the multiples of $`x^2 + x y + y^2` with weight $`1/3`, and
where $`H(0) = -1/12`. These are the class numbers that enter the Eichler–Selberg trace formula for
the Hecke operators on $`S_k(\operatorname{SL}_2(\mathbb{Z}))`.

Here $`H(D)` is _defined_ combinatorially, as a weighted count of the *reduced* forms
{forward_lean}`TauCeti.reducedForms D` of
{module}`TauCeti.NumberTheory.BinaryQuadraticForm.Reduced`: those with $`|b| \le a \le c`, and with
$`0 \le b` whenever $`|b| = a` or $`a = c`. Every positive-definite form is equivalent to exactly
one reduced form, so the count is the class count; that comparison is separate. The definition
involves no class groups, and it is a finite, decidable sum.

## Main definitions

* {forward_lean}`TauCeti.reducedFormWeight f`: the weight $`1/2`, $`1/3` or $`1` with which a
  reduced form counts.
* {forward_lean}`TauCeti.hurwitzClassNumber D`: the Hurwitz class number $`H(D)`.

## Main results

* {forward}`TauCeti.hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two`: $`H(D) = 0` when
  $`D \equiv 1, 2 (\operatorname{mod}(4))`, since a discriminant $`b^2 - 4 a c` is $`0` or $`1`
  modulo $`4` ({name (scope := "TauCeti.Algebra.QuadraticDiscriminant")}`Int.discrim_emod_four`).
* The first values $`H(3) = 1/3`, $`H(4) = 1/2`, $`H(7) = 1`, $`H(8) = 1`, $`H(12) = 4/3`,
  $`H(15) = 2` and $`H(16) = 3/2`; $`H(12)` and $`H(16)` exercise the two weights on non-primitive
  forms.
* The values $`H (4 n - t^2)` for $`n = 8, 16, 32` and $`t^2 \le 4 n`, up to $`H(128) = 7`, which
  the Eichler–Selberg trace formula needs for $`T_8`, $`T_{16}` and $`T_{32}`.

## References

* D. Zagier, _Nombres de classes et formes modulaires de poids 3/2_, C. R. Acad. Sci. Paris
  Sér. A-B *281* (1975).
* H. Cohen, _A Course in Computational Algebraic Number Theory_, GTM 138, §5.3.
* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327.
-/

@[expose] public section

open Finset

namespace TauCeti

/-- The weight with which a reduced form $`f = a x^2 + b x y + c y^2` counts in the Hurwitz class
number: $`1/2` for the multiples $`\langle a, 0, a\rangle` of $`x^2 + y^2`, $`1/3` for the nonzero
multiples $`\langle a, a, a\rangle` of $`x^2 + x y + y^2`, and $`1` for every other form. -/
def reducedFormWeight (f : BinaryQuadraticForm ℤ) : ℚ :=
  if f.b = 0 ∧ f.a = f.c then 1 / 2
  else if f.a = f.b ∧ f.b = f.c then 1 / 3
  else 1

/-- The multiples $`\langle a, 0, a\rangle` of $`x^2 + y^2` count $`1/2`. -/
@[simp] theorem reducedFormWeight_self_zero_self (a : ℤ) : reducedFormWeight ⟨a, 0, a⟩ = 1 / 2 :=
  ite_eq_left ⟨rfl, rfl⟩

/-- The nonzero multiples $`\langle a, a, a\rangle` of $`x^2 + x y + y^2` count $`1/3`. -/
@[simp] theorem reducedFormWeight_self_self_self {a : ℤ} (ha : a ≠ 0) :
    reducedFormWeight ⟨a, a, a⟩ = 1 / 3 :=
  (ite_eq_right fun h ↦ ha h.1).trans <| ite_eq_left ⟨rfl, rfl⟩

/-- Every form other than the multiples $`\langle a, 0, a\rangle` of $`x^2 + y^2` and
$`\langle a, a, a\rangle` of $`x^2 + x y + y^2` counts $`1`. -/
@[simp] theorem reducedFormWeight_eq_one {f : BinaryQuadraticForm ℤ} (h₁ : ¬(f.b = 0 ∧ f.a = f.c))
    (h₂ : ¬(f.a = f.b ∧ f.b = f.c)) : reducedFormWeight f = 1 :=
  (ite_eq_right h₁).trans <| ite_eq_right h₂

/-- Scaling by a nonzero integer does not change the weight of a form. -/
@[simp] theorem reducedFormWeight_smul {r : ℤ} (hr : r ≠ 0) (f : BinaryQuadraticForm ℤ) :
    reducedFormWeight (r • f) = reducedFormWeight f := by
  simp only [reducedFormWeight, BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
    BinaryQuadraticForm.smul_c', smul_eq_mul, mul_eq_zero, hr, false_or, mul_right_inj' hr]

/-- *The Hurwitz class number* $`H(D)`: $`H(0) = -1/12`, and for $`D \ne 0` the number of reduced
forms of discriminant $`-D`, primitive or not, each counted with its {name}`reducedFormWeight`.

The value $`H(0) = -1/12` is Zagier's normalisation, the one in which the $`t^2 = 4 n` terms of the
Eichler–Selberg trace formula absorb the contribution of the scalar matrices. $`H(D)` vanishes for
$`D \equiv 1, 2 (\operatorname{mod}(4))`
({forward}`hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two`). -/
def hurwitzClassNumber (D : ℕ) : ℚ :=
  if D = 0 then -1 / 12 else ∑ f ∈ reducedForms D, reducedFormWeight f

/-- $`H(0) = -1/12` is Zagier's normalisation, not a weighted count of reduced forms as $`H(D)` is
for $`D \ne 0` ({forward}`hurwitzClassNumber_of_ne_zero`). -/
@[simp] theorem hurwitzClassNumber_zero : hurwitzClassNumber 0 = -1 / 12 := rfl

/-- $`H(D)` for $`D \ne 0` is the weighted count of the reduced forms of discriminant $`-D`. -/
theorem hurwitzClassNumber_of_ne_zero {D : ℕ} (hD : D ≠ 0) :
    hurwitzClassNumber D = ∑ f ∈ reducedForms D, reducedFormWeight f :=
  ite_eq_right hD

/-- The Hurwitz class number $`H(D)` is $`0` for $`D \equiv 1, 2 (\operatorname{mod}(4))`. -/
@[simp]
theorem hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two {D : ℕ} (hD : D % 4 = 1 ∨ D % 4 = 2) :
    hurwitzClassNumber D = 0 := by
  rw [hurwitzClassNumber_of_ne_zero (by lia), reducedForms_eq_empty_of_mod_four_eq_one_or_two hD,
    sum_empty]

/-! ### The first values -/

/-- $`H(3) = 1/3`: the only reduced form of discriminant $`-3` is $`x^2 + x y + y^2`, which counts
$`1/3`. -/
@[simp] theorem hurwitzClassNumber_three : hurwitzClassNumber 3 = 1 / 3 := by decide +kernel

/-- $`H(4) = 1/2`: the only reduced form of discriminant $`-4` is $`x^2 + y^2`, which counts $`1/2`.
-/
@[simp] theorem hurwitzClassNumber_four : hurwitzClassNumber 4 = 1 / 2 := by decide +kernel

/-- $`H(7) = 1`: the only reduced form of discriminant $`-7` is $`x^2 + x y + 2 y^2`. -/
@[simp] theorem hurwitzClassNumber_seven : hurwitzClassNumber 7 = 1 := by decide +kernel

/-- $`H(8) = 1`: the only reduced form of discriminant $`-8` is $`x^2 + 2 y^2`. -/
@[simp] theorem hurwitzClassNumber_eight : hurwitzClassNumber 8 = 1 := by decide +kernel

/-- $`H(12) = 4/3`: the reduced forms of discriminant $`-12` are $`x^2 + 3 y^2` and the
non-primitive $`2 (x^2 + x y + y^2)`, which counts $`1/3`. -/
@[simp] theorem hurwitzClassNumber_twelve : hurwitzClassNumber 12 = 4 / 3 := by decide +kernel

/-- $`H(15) = 2`: the reduced forms of discriminant $`-15` are $`x^2 + x y + 4 y^2` and
$`2 x^2 + x y + 2 y^2`. -/
@[simp] theorem hurwitzClassNumber_fifteen : hurwitzClassNumber 15 = 2 := by decide +kernel

/-- $`H(16) = 3/2`: the reduced forms of discriminant $`-16` are $`x^2 + 4 y^2` and the
non-primitive $`2 (x^2 + y^2)`, which counts $`1/2`. -/
@[simp] theorem hurwitzClassNumber_sixteen : hurwitzClassNumber 16 = 3 / 2 := by decide +kernel

/-! ### The values for $`T_8`, $`T_{16}` and $`T_{32}`

The class numbers $`H (4 n - t^2)` for $`n = 8, 16, 32` and $`t^2 \le 4 n` that are not among the
first values. The Eichler–Selberg trace formula needs them for the traces of $`T_8`, $`T_{16}` and
$`T_{32}`. -/

/-- $`H(23) = 3`: the reduced forms of discriminant $`-23` are $`x^2 + x y + 6 y^2` and
$`2 x^2 \pm x y + 3 y^2`. -/
@[simp] theorem hurwitzClassNumber_twentyThree : hurwitzClassNumber 23 = 3 := by decide +kernel

/-- $`H(28) = 2`: the reduced forms of discriminant $`-28` are $`x^2 + 7 y^2` and
$`2 x^2 + 2 x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_twentyEight : hurwitzClassNumber 28 = 2 := by decide +kernel

/-- $`H(31) = 3`: the reduced forms of discriminant $`-31` are $`x^2 + x y + 8 y^2` and
$`2 x^2 \pm x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_thirtyOne : hurwitzClassNumber 31 = 3 := by decide +kernel

/-- $`H(32) = 3`: the reduced forms of discriminant $`-32` are $`x^2 + 8 y^2`, $`2 x^2 + 4 y^2` and
$`3 x^2 + 2 x y + 3 y^2`. -/
@[simp] theorem hurwitzClassNumber_thirtyTwo : hurwitzClassNumber 32 = 3 := by decide +kernel

/-- $`H(39) = 4`: the reduced forms of discriminant $`-39` are $`x^2 + x y + 10 y^2`,
$`2 x^2 \pm x y + 5 y^2` and $`3 x^2 + 3 x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_thirtyNine : hurwitzClassNumber 39 = 4 := by decide +kernel

/-- $`H(47) = 5`: the reduced forms of discriminant $`-47` are $`x^2 + x y + 12 y^2`,
$`2 x^2 \pm x y + 6 y^2` and $`3 x^2 \pm x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_fortySeven : hurwitzClassNumber 47 = 5 := by decide +kernel

/-- $`H(48) = 10/3`: the reduced forms of discriminant $`-48` are $`x^2 + 12 y^2`, $`2 x^2 + 6 y^2`,
$`3 x^2 + 4 y^2` and the non-primitive $`4 (x^2 + x y + y^2)`, which counts $`1/3`. -/
@[simp] theorem hurwitzClassNumber_fortyEight : hurwitzClassNumber 48 = 10 / 3 := by decide +kernel

/-- $`H(55) = 4`: the reduced forms of discriminant $`-55` are $`x^2 + x y + 14 y^2`,
$`2 x^2 \pm x y + 7 y^2` and $`4 x^2 + 3 x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_fiftyFive : hurwitzClassNumber 55 = 4 := by decide +kernel

/-- $`H(60) = 4`: the reduced forms of discriminant $`-60` are $`x^2 + 15 y^2`,
$`2 x^2 + 2 x y + 8 y^2`, $`3 x^2 + 5 y^2` and $`4 x^2 + 2 x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_sixty : hurwitzClassNumber 60 = 4 := by decide +kernel

/-- $`H(63) = 5`: the reduced forms of discriminant $`-63` are $`x^2 + x y + 16 y^2`,
$`2 x^2 \pm x y + 8 y^2`, $`3 x^2 + 3 x y + 6 y^2` and $`4 x^2 + x y + 4 y^2`. -/
@[simp] theorem hurwitzClassNumber_sixtyThree : hurwitzClassNumber 63 = 5 := by decide +kernel

/-- $`H(64) = 7/2`: the reduced forms of discriminant $`-64` are $`x^2 + 16 y^2`, $`2 x^2 + 8 y^2`,
$`4 x^2 + 4 x y + 5 y^2` and the non-primitive $`4 (x^2 + y^2)`, which counts $`1/2`. -/
@[simp] theorem hurwitzClassNumber_sixtyFour : hurwitzClassNumber 64 = 7 / 2 := by decide +kernel

/-- $`H(79) = 5`: the reduced forms of discriminant $`-79` are $`x^2 + x y + 20 y^2`,
$`2 x^2 \pm x y + 10 y^2` and $`4 x^2 \pm x y + 5 y^2`. -/
@[simp] theorem hurwitzClassNumber_seventyNine : hurwitzClassNumber 79 = 5 := by decide +kernel

/-- $`H(92) = 6`: the reduced forms of discriminant $`-92` are $`x^2 + 23 y^2`,
$`2 x^2 + 2 x y + 12 y^2`, $`3 x^2 \pm 2 x y + 8 y^2` and $`4 x^2 \pm 2 x y + 6 y^2`. -/
@[simp] theorem hurwitzClassNumber_ninetyTwo : hurwitzClassNumber 92 = 6 := by decide +kernel

/-- $`H(103) = 5`: the reduced forms of discriminant $`-103` are $`x^2 + x y + 26 y^2`,
$`2 x^2 \pm x y + 13 y^2` and $`4 x^2 \pm 3 x y + 7 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredThree : hurwitzClassNumber 103 = 5 := by decide +kernel

/-- $`H(112) = 4`: the reduced forms of discriminant $`-112` are $`x^2 + 28 y^2`, $`2 x^2 + 14 y^2`,
$`4 x^2 + 7 y^2` and $`4 x^2 + 4 x y + 8 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredTwelve : hurwitzClassNumber 112 = 4 := by
  decide +kernel

/-- $`H(119) = 10`: the reduced forms of discriminant $`-119` are $`x^2 + x y + 30 y^2`,
$`2 x^2 \pm x y + 15 y^2`, $`3 x^2 \pm x y + 10 y^2`, $`4 x^2 \pm 3 x y + 8 y^2`,
$`5 x^2 \pm x y + 6 y^2` and $`6 x^2 + 5 x y + 6 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredNineteen : hurwitzClassNumber 119 = 10 := by
  decide +kernel

/-- $`H(124) = 6`: the reduced forms of discriminant $`-124` are $`x^2 + 31 y^2`,
$`2 x^2 + 2 x y + 16 y^2`, $`4 x^2 \pm 2 x y + 8 y^2` and $`5 x^2 \pm 4 x y + 7 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredTwentyFour : hurwitzClassNumber 124 = 6 := by
  decide +kernel

/-- $`H(127) = 5`: the reduced forms of discriminant $`-127` are $`x^2 + x y + 32 y^2`,
$`2 x^2 \pm x y + 16 y^2` and $`4 x^2 \pm x y + 8 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredTwentySeven : hurwitzClassNumber 127 = 5 := by
  decide +kernel

/-- $`H(128) = 7`: the reduced forms of discriminant $`-128` are $`x^2 + 32 y^2`, $`2 x^2 + 16 y^2`,
$`3 x^2 \pm 2 x y + 11 y^2`, $`4 x^2 + 8 y^2`, $`4 x^2 + 4 x y + 9 y^2` and
$`6 x^2 + 4 x y + 6 y^2`. -/
@[simp] theorem hurwitzClassNumber_oneHundredTwentyEight : hurwitzClassNumber 128 = 7 := by
  decide +kernel

end TauCeti
