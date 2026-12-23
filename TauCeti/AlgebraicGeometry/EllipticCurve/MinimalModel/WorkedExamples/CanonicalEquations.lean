/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.WorkedExamples.Reduced
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalPairModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples
-- Proof-only: `norm_num` evaluates the integer `gcd`s.
import Mathlib.Tactic.NormNum.GCD
import scripts.DocRoles

set_option doc.verso true

/-!
# Worked examples: the two canonical equations of 11.a1, 11.a2 and 37.a1

A table of elliptic curves over $`\mathbb{Q}` stores two equations for each curve, and both are
canonical: the *reduced minimal equation* ({name}`WeierstrassCurve.IsReducedMinimal`), a long
equation minimal at every prime, and the *minimal-pair equation*
({name}`WeierstrassCurve.MinimalPairModel`), a short equation $`y^2 = x^3 + Ax + B` over
$`\mathbb{Z}` from which the naïve height $`\max(4|A|^3, 27B^2)` of the curve is computed. This file
certifies both for three curves of conductors $`11` and $`37`.

```table
| LMFDB label | Cremona label | reduced minimal equation | $`\Delta_{\min}` | minimal-pair $`(A, B)` |
|---|---|---|---|---|
| 11.a1 | 11a2 | $`[0, -1, 1, -7820, -263580]` | $`-11` | $`(-10135152, -12419196912)` |
| 11.a2 | 11a1 | $`[0, -1, 1, -10, -20]` | $`-11^5` | $`(-13392, -1080432)` |
| 37.a1 | 37a1 | $`[0, 0, 1, -1, 0]` | $`37` | $`(-16, 16)` |
```

*The reduced minimal equations.* Each of the three equations has $`\Delta` coprime to $`c_4`, so it
is minimal at every prime ({name}`WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime`), and
its coefficients $`a_1, a_3 \in \{0, 1\}`, $`a_2 \in \{-1, 0, 1\}` are in reduced form. By
uniqueness of the reduced minimal equation ({name}`WeierstrassCurve.existsUnique_reducedMinimal`),
it is the only reduced minimal equation in its $`\mathbb{Q}`-isomorphism class: every curve
isomorphic to it has it as its {name}`WeierstrassCurve.reducedMinimalModel`. This is what lets a
label name an equation. This, and the minimal discriminant $`|\Delta_{\min}|` read off it, is proved
in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.WorkedExamples.Reduced`.

*The minimal-pair equations.* Completing the square and the cube carries an equation with invariants
$`c_4, c_6` to $`y^2 = x^3 - 27c_4x - 54c_6`. For 11.a1 and 11.a2 this pair is already a minimal
pair: the {name}`gcd` of $`A` and $`B` is $`432 = 2^4 \cdot 3^3`, and $`2^6 \nmid B`. For 37.a1 the
pair $`(-1296, 11664) = (-3^4 \cdot 16, 3^6 \cdot 16)` is divisible by $`(3^4, 3^6)`, and dividing
out leaves $`(-16, 16)`. By uniqueness of the minimal-pair equation
({name}`WeierstrassCurve.minimalPairModel_unique`) these are the equations of
{name}`WeierstrassCurve.minimalPairModel`, and their heights are the naïve heights of the curves.

*The two canonical equations differ.* A minimal-pair equation need not be minimal at $`2` and $`3`.
For all three curves the change of variables from the minimal-pair equation to the reduced minimal
equation has $`u = 2` or $`u = 6`, which is not a unit of $`\mathbb{Z}`, so the minimal-pair
equation is not globally minimal ({name}`WeierstrassCurve.not_isGlobalMinimal_of_smul_eq`). For
37.a1 its discriminant is $`2^{12} \cdot 37`.

The LMFDB and Cremona labels of the two curves of conductor $`11` are swapped: the equation
$`y^2 + y = x^3 - x^2 - 10x - 20` is Cremona's 11a1 and the LMFDB's 11.a2. Both curves are
certified, with the LMFDB names {forward_lean (ns := TauCeti.WorkedExamples)}`curve11a1` of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples` and
{forward_lean (ns := TauCeti.WorkedExamples)}`curve11a2` of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples`.

## Main results

* {forward}`TauCeti.WorkedExamples.minimalPairModel_model_curve11a1` and its two companions: the
  minimal-pair equations.
* {forward}`TauCeti.WorkedExamples.naiveHeight_curve11a1` and its two companions: the naïve heights.
* {forward}`TauCeti.WorkedExamples.not_isGlobalMinimal_minimalPairCurve11a1` and its two companions:
  the minimal-pair equations are not globally minimal.

## References

* J. E. Cremona, _Algorithms for Modular Elliptic Curves_, 2nd ed., Cambridge University Press,
  1997: reduced minimal equations, and the tables.
* J. S. Balakrishnan, W. Ho, N. Kaplan, S. Spicer, W. Stein, J. Weigandt, *Databases of elliptic
  curves ordered by height and distributions of Selmer groups and ranks*, LMS J. Comput. Math.
  *19* (2016), 351–370: the minimal-pair short equation and its height.
* The L-functions and modular forms database, elliptic curves 11.a1, 11.a2 and 37.a1.
-/

public section

open WeierstrassCurve

namespace TauCeti.WorkedExamples

/-! ### Minimal-pair equations and naïve heights -/

/-- The minimal-pair equation $`y^2 = x^3 - 10135152x - 12419196912` of 11.a1. -/
abbrev minimalPairCurve11a1 : WeierstrassCurve ℤ := shortCurve (-10135152) (-12419196912)

/-- The minimal-pair equation $`y^2 = x^3 - 13392x - 1080432` of 11.a2. -/
abbrev minimalPairCurve11a2 : WeierstrassCurve ℤ := shortCurve (-13392) (-1080432)

/-- The minimal-pair equation $`y^2 = x^3 - 16x + 16` of 37.a1. -/
abbrev minimalPairCurve37a1 : WeierstrassCurve ℤ := shortCurve (-16) 16

/-- The changes of variables $`(u, r, s, t) = (6, -12, 0, 108)`, carrying the minimal-pair
equations of 11.a1 and 11.a2 to their reduced minimal equations. -/
private def variableChangeElevenA : VariableChange ℚ :=
  ⟨Units.mk0 6 (by norm_num), -12, 0, 108⟩

/-- The change of variables $`(u, r, s, t) = (2, 0, 0, 4)`, carrying the minimal-pair equation of
37.a1 to its reduced minimal equation. -/
private def variableChangeThirtySevenA : VariableChange ℚ :=
  ⟨Units.mk0 2 (by norm_num), 0, 0, 4⟩

private theorem variableChangeElevenA_smul_minimalPairCurve11a1 :
    variableChangeElevenA • minimalPairCurve11a1.baseChange ℚ = curve11a1.baseChange ℚ := by
  ext <;> norm_num [variableChangeElevenA, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange]

private theorem variableChangeElevenA_smul_minimalPairCurve11a2 :
    variableChangeElevenA • minimalPairCurve11a2.baseChange ℚ = curve11a2.baseChange ℚ := by
  ext <;> norm_num [variableChangeElevenA, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange]

private theorem variableChangeThirtySevenA_smul_minimalPairCurve37a1 :
    variableChangeThirtySevenA • minimalPairCurve37a1.baseChange ℚ = curve37a1.baseChange ℚ := by
  ext <;> norm_num [variableChangeThirtySevenA, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange]

/-- $`y^2 = x^3 - 10135152x - 12419196912` is a minimal pair: the {name}`gcd` of its coefficients is
$`432 = 2^4 \cdot 3^3`, and $`2^6` does not divide $`B`. -/
theorem isMinimalPairNF_minimalPairCurve11a1 : IsMinimalPairNF minimalPairCurve11a1 :=
  .of_forall_le 4 (by norm_num) (by norm_num) fun ℓ hℓ hp ↦ by
    interval_cases ℓ <;> first | exact absurd hp Nat.not_prime_one | norm_num at hp ⊢

/-- $`y^2 = x^3 - 13392x - 1080432` is a minimal pair: the {name}`gcd` of its coefficients is
$`432 = 2^4 \cdot 3^3`, and $`2^6` does not divide $`B`. -/
theorem isMinimalPairNF_minimalPairCurve11a2 : IsMinimalPairNF minimalPairCurve11a2 :=
  .of_forall_le 4 (by norm_num) (by norm_num) fun ℓ hℓ hp ↦ by
    interval_cases ℓ <;> first | exact absurd hp Nat.not_prime_one | norm_num at hp ⊢

/-- $`y^2 = x^3 - 16x + 16` is a minimal pair: the {name}`gcd` of its coefficients is $`2^4`, and
$`2^6` does not divide $`16`. -/
theorem isMinimalPairNF_minimalPairCurve37a1 : IsMinimalPairNF minimalPairCurve37a1 :=
  .of_forall_le 2 (by norm_num) (by norm_num) fun ℓ hℓ hp ↦ by
    interval_cases ℓ <;> first | exact absurd hp Nat.not_prime_one | norm_num at hp ⊢

/-- The minimal-pair model $`y^2 = x^3 - 10135152x - 12419196912` of 11.a1. -/
private def minimalPairModelCurve11a1 : MinimalPairModel (curve11a1.baseChange ℚ) :=
  ⟨minimalPairCurve11a1, isMinimalPairNF_minimalPairCurve11a1, _,
    variableChangeElevenA_smul_minimalPairCurve11a1⟩

/-- The minimal-pair model $`y^2 = x^3 - 13392x - 1080432` of 11.a2. -/
private def minimalPairModelCurve11a2 : MinimalPairModel (curve11a2.baseChange ℚ) :=
  ⟨minimalPairCurve11a2, isMinimalPairNF_minimalPairCurve11a2, _,
    variableChangeElevenA_smul_minimalPairCurve11a2⟩

/-- The minimal-pair model $`y^2 = x^3 - 16x + 16` of 37.a1. -/
private def minimalPairModelCurve37a1 : MinimalPairModel (curve37a1.baseChange ℚ) :=
  ⟨minimalPairCurve37a1, isMinimalPairNF_minimalPairCurve37a1, _,
    variableChangeThirtySevenA_smul_minimalPairCurve37a1⟩

/-- *The minimal-pair equation of 11.a1* is $`y^2 = x^3 - 10135152x - 12419196912`. -/
@[simp]
theorem minimalPairModel_model_curve11a1 :
    (minimalPairModel (curve11a1.baseChange ℚ)).model = minimalPairCurve11a1 :=
  minimalPairModel_unique _ _ minimalPairModelCurve11a1

/-- *The minimal-pair equation of 11.a2* is $`y^2 = x^3 - 13392x - 1080432`. -/
@[simp]
theorem minimalPairModel_model_curve11a2 :
    (minimalPairModel (curve11a2.baseChange ℚ)).model = minimalPairCurve11a2 :=
  minimalPairModel_unique _ _ minimalPairModelCurve11a2

/-- *The minimal-pair equation of 37.a1* is $`y^2 = x^3 - 16x + 16`. -/
@[simp]
theorem minimalPairModel_model_curve37a1 :
    (minimalPairModel (curve37a1.baseChange ℚ)).model = minimalPairCurve37a1 :=
  minimalPairModel_unique _ _ minimalPairModelCurve37a1

/-- *The naïve height of 11.a1* is $`27 \cdot 12419196912^2`. -/
@[simp]
theorem naiveHeight_curve11a1 :
    naiveHeight (curve11a1.baseChange ℚ) = 4164384202353819065088 := by
  rw [naiveHeight_eq minimalPairModelCurve11a1, MinimalPairModel.height_def]
  norm_num [minimalPairModelCurve11a1]

/-- *The naïve height of 11.a2* is $`27 \cdot 1080432^2`. -/
@[simp]
theorem naiveHeight_curve11a2 : naiveHeight (curve11a2.baseChange ℚ) = 31517999278848 := by
  rw [naiveHeight_eq minimalPairModelCurve11a2, MinimalPairModel.height_def]
  norm_num [minimalPairModelCurve11a2]

/-- *The naïve height of 37.a1* is $`4 \cdot 16^3 = 16384`. -/
@[simp]
theorem naiveHeight_curve37a1 : naiveHeight (curve37a1.baseChange ℚ) = 16384 := by
  rw [naiveHeight_eq minimalPairModelCurve37a1, MinimalPairModel.height_def]
  norm_num [minimalPairModelCurve37a1]

/-! ### The minimal-pair equations are not minimal -/

/-- The base change of the minimal-pair equation of 11.a1 is an elliptic curve, being isomorphic to
11.a1. -/
instance : (minimalPairCurve11a1.baseChange ℚ).IsElliptic :=
  minimalPairModelCurve11a1.isElliptic_baseChange_model

/-- The base change of the minimal-pair equation of 11.a2 is an elliptic curve, being isomorphic to
11.a2. -/
instance : (minimalPairCurve11a2.baseChange ℚ).IsElliptic :=
  minimalPairModelCurve11a2.isElliptic_baseChange_model

/-- The base change of the minimal-pair equation of 37.a1 is an elliptic curve, being isomorphic to
37.a1. -/
instance : (minimalPairCurve37a1.baseChange ℚ).IsElliptic :=
  minimalPairModelCurve37a1.isElliptic_baseChange_model

/-- *The minimal-pair equation of 11.a1 is not globally minimal*: it is carried to the reduced
minimal equation with $`u = 6`. -/
theorem not_isGlobalMinimal_minimalPairCurve11a1 :
    ¬ IsGlobalMinimal ℤ (minimalPairCurve11a1.baseChange ℚ) :=
  not_isGlobalMinimal_of_smul_eq isReducedMinimal_curve11a1.isGlobalMinimal _
    variableChangeElevenA_smul_minimalPairCurve11a1
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [variableChangeElevenA]

/-- *The minimal-pair equation of 11.a2 is not globally minimal*: it is carried to the reduced
minimal equation with $`u = 6`. -/
theorem not_isGlobalMinimal_minimalPairCurve11a2 :
    ¬ IsGlobalMinimal ℤ (minimalPairCurve11a2.baseChange ℚ) :=
  not_isGlobalMinimal_of_smul_eq isReducedMinimal_curve11a2.isGlobalMinimal _
    variableChangeElevenA_smul_minimalPairCurve11a2
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [variableChangeElevenA]

/-- *The minimal-pair equation of 37.a1 is not globally minimal*: it is carried to the reduced
minimal equation with $`u = 2`, and its discriminant is $`2^{12} \cdot 37`. -/
theorem not_isGlobalMinimal_minimalPairCurve37a1 :
    ¬ IsGlobalMinimal ℤ (minimalPairCurve37a1.baseChange ℚ) :=
  not_isGlobalMinimal_of_smul_eq isReducedMinimal_curve37a1.isGlobalMinimal _
    variableChangeThirtySevenA_smul_minimalPairCurve37a1
    fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [variableChangeThirtySevenA]

end TauCeti.WorkedExamples
