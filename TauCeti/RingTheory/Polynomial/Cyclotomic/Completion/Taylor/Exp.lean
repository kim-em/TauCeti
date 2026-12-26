/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential-coordinate Taylor expansion

Let $`\zeta` be a root of $`\Phi_n`, $`n \in S`, in a commutative $`R`-algebra $`B` that is also a
$`\mathbb{Q}`-algebra. Habiro (§1) expands $`R[q]^S` at $`\zeta` in the additive coordinate
$`X = q - \zeta`; this is {name}`TauCeti.CycloCompletion.taylorAt`. Here that expansion is written
in an exponential coordinate $`t`, with $`q = \zeta \exp (-t)`, by the change of variable
$`X = \zeta (\exp (-t) - 1)`. {forward}`TauCeti.CycloCompletion.expTaylorAt` composes
{name (full := TauCeti.CycloCompletion.taylorAt)}`taylorAt` with Mathlib's substitution homomorphism
{name}`PowerSeries.substAlgHom` at this series, whose constant coefficient is zero. A polynomial
$`p` goes to $`p (\zeta \exp (-t))`.

The exponential series divides by factorials, so this coordinate needs the $`\mathbb{Q}`-algebra
structure. The additive expansion uses Hasse derivatives and exists over every coefficient algebra.

## Main definitions

* {forward}`TauCeti.CycloCompletion.expTaylorAt`: the exponential-coordinate Taylor expansion
  (an $`R`-algebra homomorphism $`R[q]^S \to B[\![X]\!]`) at a root of $`\Phi_n`, $`n \in S`.

## Main results

* {forward}`TauCeti.CycloCompletion.expTaylorAt_apply`: the substitution equation.
* {forward}`TauCeti.CycloCompletion.expTaylorAt_fromPoly`: on polynomials, $`q = \zeta \exp (-t)`.
* {forward}`TauCeti.CycloCompletion.constantCoeff_expTaylorAt`: the constant coefficient is the
  value at $`\zeta`.
* {forward}`TauCeti.CycloCompletion.isLocallyConstant_coeff_expTaylorAt`,
  {forward}`TauCeti.CycloCompletion.continuous_expTaylorAt`: each coefficient is locally constant,
  so the expansion is continuous for the coefficientwise topology.

## References

* K. Habiro, _Cyclotomic completions of polynomial rings_, Publ. Res. Inst. Math. Sci. *40*
  (2004), 1127–1146, §1, for the additive Taylor expansion at a root of unity.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]
  [Algebra ℚ B]

/-- The exponential-coordinate Taylor expansion of $`R[q]^S` at a root {lean}`ζ` of $`\Phi_n`,
$`n \in S`, in a commutative {lean}`R`-algebra {lean}`B` that is a $`\mathbb{Q}`-algebra. It is the
additive expansion {name}`TauCeti.CycloCompletion.taylorAt` in $`X = q - \zeta` followed by
Mathlib's {name}`PowerSeries.substAlgHom` for the change of variable $`X = \zeta (\exp (-t) - 1)`,
so that $`q = \zeta \exp (-t)`. -/
noncomputable def expTaylorAt (hn : n ∈ S) (ζ : B) (hζ : aeval ζ (cyclotomic n R) = 0) :
    CycloCompletion R S →ₐ[R] B⟦X⟧ :=
  ((PowerSeries.substAlgHom
    (a := PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1))
    (.of_constantCoeff_zero' (by simp))).restrictScalars R).comp (taylorAt hn ζ hζ)

variable (hn : n ∈ S) (ζ : B) (hζ : aeval ζ (cyclotomic n R) = 0)

/-- *The substitution equation.* The exponential-coordinate expansion is the additive expansion
with $`\zeta (\exp (-t) - 1)` substituted for $`X = q - \zeta`. -/
theorem expTaylorAt_apply (x : CycloCompletion R S) :
    expTaylorAt hn ζ hζ x =
      (taylorAt hn ζ hζ x).subst
        (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) := by
  rw [expTaylorAt, AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom]

/-- On polynomials the exponential coordinate is $`q = \zeta \exp (-t)`: a polynomial {lean}`p` goes
to $`p (\zeta \exp (-t))`. -/
@[simp]
theorem expTaylorAt_fromPoly (p : R[X]) :
    expTaylorAt hn ζ hζ (fromPoly R S p) =
      aeval (PowerSeries.C ζ * PowerSeries.rescale (-1) (PowerSeries.exp B)) p := by
  have h : aeval (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1))
      (X + C ζ) = PowerSeries.C ζ * PowerSeries.rescale (-1) (PowerSeries.exp B) := by
    simp [mul_sub]
  rw [expTaylorAt_apply, taylorAt_fromPoly,
    PowerSeries.subst_coe (.of_constantCoeff_zero' (by simp))]
  simp [taylor_apply, aeval_comp, h]

/-- The constant coefficient of the exponential-coordinate expansion at {lean}`ζ` is the value at
{lean}`ζ`. It is a pre-simp lemma, so that it applies before {name}`expTaylorAt_fromPoly` rewrites
the expansion of a polynomial. -/
@[simp↓]
theorem constantCoeff_expTaylorAt (x : CycloCompletion R S) :
    PowerSeries.constantCoeff (expTaylorAt hn ζ hζ x) = evalRoot hn ζ hζ x := by
  rw [expTaylorAt_apply, ← constantCoeff_taylorAt hn ζ hζ x]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero' (by simp) _).trans
    (Algebra.algebraMap_self_apply _)

/-- Each coefficient of the exponential-coordinate expansion is locally constant: by
{name}`PowerSeries.coeff_subst_eq_sum_range`, it is a finite combination of coefficients of the
additive expansion, which are locally constant. -/
theorem isLocallyConstant_coeff_expTaylorAt (k : ℕ) :
    IsLocallyConstant fun x : CycloCompletion R S ↦
      PowerSeries.coeff k (expTaylorAt hn ζ hζ x) := by
  have hg : PowerSeries.constantCoeff
      (PowerSeries.C ζ * (PowerSeries.rescale (-1) (PowerSeries.exp B) - 1)) = 0 := by simp
  simp_rw [expTaylorAt_apply, PowerSeries.coeff_subst_eq_sum_range _ hg k]
  generalize Finset.range (k + 1) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((isLocallyConstant_coeff_taylorAt hn ζ hζ j).comp (· • _)).add ih

open PowerSeries.WithPiTopology in
/-- The exponential-coordinate expansion is continuous for the coefficientwise topology on
{lean}`B⟦X⟧`, whatever the topology on {lean}`B`. -/
@[fun_prop, continuity]
theorem continuous_expTaylorAt [TopologicalSpace B] : Continuous (expTaylorAt hn ζ hζ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (tendsto_iff_coeff_tendsto (R := B) _ _ _).mpr fun k ↦
    ((isLocallyConstant_coeff_expTaylorAt hn ζ hζ k).continuous).tendsto x

end CycloCompletion

end TauCeti
