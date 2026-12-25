/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree
public import TauCeti.NumberTheory.NumberField.IntegralSqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic base of the candidate genus field, as a quadratic field

For a squarefree integer $`d`,
{name (full := TauCeti.Multiquadratic.candidateGenusFieldBase)}`candidateGenusFieldBase` hd is the
copy of $`\mathbb{Q}(\sqrt{d})` cut out inside
{name (full := TauCeti.Multiquadratic.candidateGenusField)}`candidateGenusField` hd by the chosen
square root
{name (full := TauCeti.Multiquadratic.candidateGenusFieldBaseRoot)}`candidateGenusFieldBaseRoot` hd
of $`d`. The quadratic-field API of the number-field quadratic module and of the multiquadratic
quadratic-field modules — the ring of integers, the discriminant, the ramified primes, the
conjugation — is phrased for a number field $`K` presented by an algebraic integer
$`\theta : \mathcal{O} K` with

$`\operatorname{minpoly}(\mathbb{Z}, \theta) = X^2 - d` and
$`\operatorname{Algebra.adjoin}(\mathbb{Q}, \{\theta\}) = \top` (in $`K`).

This file supplies that presentation for the embedded base, so those results become available for
it. The generator is
{forward (full := TauCeti.Multiquadratic.candidateGenusFieldBaseGen)}`candidateGenusFieldBaseGen`,
the chosen root packaged as an algebraic integer; its minimal polynomial is $`X^2 - d` as soon as
$`d` is not a rational square ({name}`NumberField.minpoly_integralSqrt`), and it generates the base
over $`\mathbb{Q}` because the base is by definition the simple extension it generates.

## Main definitions

* {forward}`TauCeti.Multiquadratic.candidateGenusFieldBaseSqrt`: the chosen square root of $`d`,
  viewed as an element of the embedded base rather than of the whole candidate genus field.
* {forward}`TauCeti.Multiquadratic.candidateGenusFieldBaseGen`: the same element as an algebraic
  integer.

## Main results

* {forward}`TauCeti.Multiquadratic.minpoly_candidateGenusFieldBaseGen`: its minimal polynomial over
  $`\mathbb{Z}` is $`X^2 - d`, for $`d` not a rational square.
* {forward}`TauCeti.Multiquadratic.adjoin_candidateGenusFieldBaseSqrt_eq_top`: the chosen root
  generates the base as an intermediate field.
* {forward}`TauCeti.Multiquadratic.adjoin_candidateGenusFieldBaseGen_eq_top`: it generates the base
  over $`\mathbb{Q}`.
-/

public section

open IntermediateField Polynomial

open scoped NumberField

namespace TauCeti.Multiquadratic

variable {d : ℤ}

/-- The chosen square root of {lean}`d`, viewed inside the embedded base $`\mathbb{Q}(\sqrt{d})` of
the candidate genus field rather than inside the candidate genus field itself. -/
noncomputable def candidateGenusFieldBaseSqrt (hd : Squarefree d) :
    candidateGenusFieldBase hd :=
  ⟨candidateGenusFieldBaseRoot hd, candidateGenusFieldBaseRoot_mem hd⟩

@[simp] theorem candidateGenusFieldBaseSqrt_val (hd : Squarefree d) :
    (candidateGenusFieldBaseSqrt hd : candidateGenusField hd) = candidateGenusFieldBaseRoot hd :=
  -- `(rfl)` rather than `rfl`: the definition is not `@[expose]`, so the parentheses opt out of
  -- exporting the definitional equality that this lemma exists to replace.
  (rfl)

@[simp] theorem candidateGenusFieldBaseSqrt_sq (hd : Squarefree d) :
    candidateGenusFieldBaseSqrt hd ^ 2 = algebraMap ℤ (candidateGenusFieldBase hd) d := by
  -- Both sides are compared in `candidateGenusField hd`, where the statement is
  -- `candidateGenusFieldBaseRoot_sq` up to rewriting `algebraMap ℤ _` as an `Int.cast`.
  apply Subtype.ext
  rw [IntermediateField.coe_pow, candidateGenusFieldBaseSqrt_val, candidateGenusFieldBaseRoot_sq]
  simp

/-- The chosen square root of {lean}`d`, as an algebraic integer of the embedded base. This is the
$`\theta` of the quadratic-field presentation
$`\operatorname{minpoly}(\mathbb{Z}, \theta) = X^2 - d`,
$`\operatorname{Algebra.adjoin}(\mathbb{Q}, \{\theta\}) = \top`. -/
noncomputable def candidateGenusFieldBaseGen (hd : Squarefree d) :
    𝓞 (candidateGenusFieldBase hd) :=
  NumberField.integralSqrt (candidateGenusFieldBaseSqrt_sq hd)

@[simp] theorem coe_candidateGenusFieldBaseGen (hd : Squarefree d) :
    ((candidateGenusFieldBaseGen hd : 𝓞 (candidateGenusFieldBase hd)) :
      candidateGenusFieldBase hd) = candidateGenusFieldBaseSqrt hd := by
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact NumberField.algebraMap_integralSqrt _

/-- *The minimal polynomial of the base generator is $`X^2 - d`*, for {lean}`d` not a rational
square. Together with {forward}`adjoin_candidateGenusFieldBaseGen_eq_top` this presents
{lean}`candidateGenusFieldBase hd` as the quadratic field $`\mathbb{Q}(\sqrt{d})` in the form the
quadratic-field API expects. -/
theorem minpoly_candidateGenusFieldBaseGen (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    minpoly ℤ (candidateGenusFieldBaseGen hd) = X ^ 2 - C d :=
  NumberField.minpoly_integralSqrt _ hnsq

/-- The chosen square root of {lean}`d` generates the embedded base as an intermediate field: the
base is by definition the simple extension it generates, read one level down. -/
theorem adjoin_candidateGenusFieldBaseSqrt_eq_top (hd : Squarefree d) :
    adjoin ℚ {candidateGenusFieldBaseSqrt hd} = ⊤ := by
  -- Compare the two sides through their images in `candidateGenusField hd`.
  have himage : (candidateGenusFieldBase hd).val '' {candidateGenusFieldBaseSqrt hd} =
      {candidateGenusFieldBaseRoot hd} := by simp
  refine IntermediateField.map_injective (candidateGenusFieldBase hd).val ?_
  refine (IntermediateField.adjoin_map ℚ _ _).trans ?_
  refine Eq.trans ?_ (IntermediateField.lift_top (F := ℚ) (candidateGenusFieldBase hd)).symm
  rw [himage, candidateGenusFieldBase_def]

/-- *The base generator generates the base over $`\mathbb{Q}`.* The embedded base is by definition
the simple extension generated by the chosen square root of {lean}`d`; being integral, that root
generates the base already as a $`\mathbb{Q}`-algebra. -/
theorem adjoin_candidateGenusFieldBaseGen_eq_top (hd : Squarefree d) :
    Algebra.adjoin ℚ {((candidateGenusFieldBaseGen hd : 𝓞 (candidateGenusFieldBase hd)) :
      candidateGenusFieldBase hd)} = ⊤ := by
  have hint : IsIntegral ℚ (candidateGenusFieldBaseSqrt hd) :=
    IsIntegral.of_pow (n := 2) (by norm_num)
      (by rw [candidateGenusFieldBaseSqrt_sq]; exact isIntegral_algebraMap)
  rw [coe_candidateGenusFieldBaseGen,
    ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    adjoin_candidateGenusFieldBaseSqrt_eq_top hd]
  rfl

end TauCeti.Multiquadratic
