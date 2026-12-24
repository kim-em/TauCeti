/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
public import TauCeti.MeasureTheory.Group.Arithmetic
public import TauCeti.RepresentationTheory.Compact.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for averaging symbols over a compact group

The Haar average of a symbol over a compact group $`G` acting on $`\mathbb{R}^n` and on the
coefficients ({name}`TauCeti.Symbol.average`) is computed here for the two smallest groups. Together
the two computations pin down the normalization of the average: it is taken against the normalized
Haar measure {name}`TauCeti.haarProb` of $`G`, so that it is the mean of the transported symbols and
not their sum.

* *The trivial group.* For the trivial group {name}`Unit`, acting trivially, normalized Haar
  averaging sends every symbol $`a` to itself
  ({forward (full := TauCeti.AveragingExample.average_unit)}`average_unit`), so it sends the
  quantization $`\operatorname{Op}(a)` to itself and not to $`0`. This rules out a zero or
  degenerate average; it cannot tell a mean from a sum, since on a one-element group the two
  coincide.
* *The reflection group.* The group {lean}`ℤˣ` $`= \{\pm 1\}` acts on $`\mathbb{R}^n` by
  $`\varepsilon \mapsto (x \mapsto \varepsilon x)`
  ({forward (full := TauCeti.AveragingExample.reflection)}`reflection`), and trivially on the
  coefficients. Since the frequencies move by the inverse transpose $`\varepsilon`, the average of a
  symbol $`a` is

  $`\operatorname{avg}(a)(x, \xi) = (a(x, \xi) + a(-x, -\xi)) / 2`

  ({forward (full := TauCeti.AveragingExample.coefficient_average_reflection)}`coefficient_average_reflection`),
  and its quantization is the mean of $`\operatorname{Op}(a)` and of the operator
  $`u \mapsto \operatorname{Op}(a)(u \circ (-1))(-\cdot)` conjugated by the reflection
  ({forward (full := TauCeti.AveragingExample.quantizeSchwartzValue_average_reflection)}`quantizeSchwartzValue_average_reflection`).
  So averaging fixes exactly the symbols that are even in $`(x, \xi)`
  ({forward (full := TauCeti.AveragingExample.average_reflection_eq_self_iff)}`average_reflection_eq_self_iff`)
  and kills those that are odd
  ({forward (full := TauCeti.AveragingExample.average_reflection_eq_zero_of_odd)}`average_reflection_eq_zero_of_odd`).
  In particular the average of the symbol $`x_j` of multiplication by a coordinate is
  $`(x_j - x_j) / 2 = 0`
  ({forward (full := TauCeti.AveragingExample.average_reflection_coordSubSymbol)}`average_reflection_coordSubSymbol`),
  and its averaged operator is $`0`
  ({forward (full := TauCeti.AveragingExample.quantizeSchwartzValue_average_reflection_coordSubSymbol)}`quantizeSchwartzValue_average_reflection_coordSubSymbol`),
  whereas the average of a constant symbol, for instance of the identity, is $`(1 + 1) / 2 = 1`
  ({forward (full := TauCeti.AveragingExample.average_reflection_const)}`average_reflection_const`):
  this is the check showing that the average is a mean and not a sum, which would give $`2`. On
  $`\mathbb{R}` these are the averages $`(x - x) / 2 = 0` of multiplication by $`x` and
  $`(1 + 1) / 2 = 1` of the identity.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace TauCeti.AveragingExample

open Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### The trivial group -/

/-- *Averaging over the trivial group is the identity.* For the trivial group {name}`Unit`, acting
trivially on $`\mathbb{R}^n` and on the coefficients, the normalized Haar average of every symbol is
the symbol itself. -/
theorem average_unit [CompleteSpace (V →L[ℂ] W)] (a : Symbol n V W m) :
    average (haarProb Unit) (ρ := 1) (σ := 1) (τ := 1) continuous_of_discreteTopology
      continuous_of_discreteTopology continuous_of_discreteTopology a = a :=
  average_eq_self _ _ _ _ fun _ ↦ transport_one a

/-! ### The reflection group -/

variable (n) in
/-- The action of the reflection group {lean}`ℤˣ` $`= \{\pm 1\}` on $`\mathbb{R}^n`: $`\varepsilon`
acts by $`x \mapsto \varepsilon x`. -/
def reflection : ℤˣ →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ (CoordinateSpace n)).toMonoidHom.comp
    (Units.map (Int.castRingHom (CoordinateSpace n →L[ℝ] CoordinateSpace n)).toMonoidHom)

@[simp]
theorem reflection_apply (ε : ℤˣ) (x : CoordinateSpace n) : reflection n ε x = (ε : ℤ) • x := by
  simp [reflection]

/-- Each reflection is its own inverse. -/
@[simp]
theorem reflection_symm_apply (ε : ℤˣ) (x : CoordinateSpace n) :
    (reflection n ε).symm x = (ε : ℤ) • x := by
  simp [ContinuousLinearEquiv.symm_apply_eq, smul_smul, ← Units.val_mul]

/-- Each reflection is its own adjoint, so frequencies, which move by the inverse transpose, move
by the same sign as positions. -/
@[simp]
theorem adjoint_reflection (ε : ℤˣ) :
    ContinuousLinearMap.adjoint (reflection n ε : CoordinateSpace n →L[ℝ] CoordinateSpace n) =
      reflection n ε :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ by
    simp [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right]).symm

variable [CompleteSpace (V →L[ℂ] W)]

/-- *Averaging over the reflection group.* For {lean}`ℤˣ` $`= \{\pm 1\}` acting on $`\mathbb{R}^n`
by {name}`TauCeti.AveragingExample.reflection` and trivially on the coefficients, the normalized
Haar average of a symbol is $`\operatorname{avg}(a)(x, \xi) = (a(x, \xi) + a(-x, -\xi)) / 2`. -/
theorem coefficient_average_reflection (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a).coefficient p =
      (2 : ℝ)⁻¹ • (a.coefficient p + a.coefficient (-p)) := by
  obtain ⟨x, ξ⟩ := p
  rw [coefficient_average, integral_haarProb, UnitsInt.univ, Finset.sum_pair (by decide)]
  simp [ContinuousLinearEquiv.one_eq_refl, ContinuousLinearEquiv.adjointEquiv_apply,
    ContinuousLinearMap.adjoint_id]

omit [CompleteSpace (V →L[ℂ] W)] in
/-- *The averaged operator over the reflection group* is the mean of $`\operatorname{Op}(a)` and of
its conjugate by the reflection:
$`\operatorname{Op}(\operatorname{avg}(a))\, u(x) = (\operatorname{Op}(a)\, u(x) + \operatorname{Op}(a)\, (u \circ (-1))(-x)) / 2`.
-/
theorem quantizeSchwartzValue_average_reflection [CompleteSpace W] (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1)
        continuous_of_discreteTopology continuous_of_discreteTopology
        continuous_of_discreteTopology a).coefficient u x =
      (2 : ℝ)⁻¹ • (quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue a.coefficient
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflection n (-1)) u) (-x)) := by
  rw [quantizeSchwartzValue_average, integral_haarProb, UnitsInt.univ,
    Finset.sum_pair (by decide)]
  simp [ContinuousLinearEquiv.one_eq_refl]

/-- *Averaging over the reflection group fixes exactly the even symbols*, those with
$`a(-x, -\xi) = a(x, \xi)`. -/
theorem average_reflection_eq_self_iff (a : Symbol n V W m) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a = a ↔
      ∀ p, a.coefficient (-p) = a.coefficient p := by
  simp only [Symbol.ext_iff, funext_iff, coefficient_average_reflection,
    inv_smul_eq_iff₀ (two_ne_zero' ℝ), two_smul, add_right_inj]

/-- *Averaging over the reflection group kills the odd symbols*, those with
$`a(-x, -\xi) = -a(x, \xi)`. -/
theorem average_reflection_eq_zero_of_odd {a : Symbol n V W m}
    (ha : ∀ p, a.coefficient (-p) = -a.coefficient p) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a = 0 :=
  Symbol.ext (funext fun p ↦ by simp only [coefficient_average_reflection, ha]; simp)

/-- *The average of multiplication by a coordinate* over the reflection group is
$`(x_j - x_j) / 2 = 0`: the symbol $`x_j` is odd. -/
theorem average_reflection_coordSubSymbol [CompleteSpace (W →L[ℂ] W)] (j : Fin n) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology
        (coordSubSymbol (W := W) 0 j) = 0 :=
  average_reflection_eq_zero_of_odd fun p ↦ by simp [neg_smul]

/-- *The averaged operator of multiplication by a coordinate* over the reflection group is $`0`:
$`(x_j u(x) + (-x_j) u(x)) / 2 = 0`. -/
theorem quantizeSchwartzValue_average_reflection_coordSubSymbol [CompleteSpace (W →L[ℂ] W)]
    (j : Fin n)
    (u : 𝓢(CoordinateSpace n, W)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1)
        continuous_of_discreteTopology continuous_of_discreteTopology
        continuous_of_discreteTopology (coordSubSymbol (W := W) 0 j)).coefficient u x = 0 := by
  rw [average_reflection_coordSubSymbol]
  exact quantizeSchwartzValue_zero_left u x

/-- *The average of a constant symbol* over the reflection group is the symbol itself: for the
identity, $`(1 + 1) / 2 = 1`. -/
theorem average_reflection_const (T : V →L[ℂ] W) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology (const T) = const T :=
  (average_reflection_eq_self_iff _).2 fun _ ↦ by simp

end TauCeti.AveragingExample
