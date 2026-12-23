/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Calculus.FDeriv.RelativeCondition
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.CStarAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The condition number of inversion in a C⋆-ring

The derivative of inversion at a unit $`a` of a complete normed algebra is
$`E \mapsto -a^{-1} E a^{-1}`. In a C⋆-ring the operator norm of $`E \mapsto b E b` is $`\|b\|^2`
({name}`ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self`). With Rice's formula
{name}`TauCeti.relativeCondition_eq`, the relative condition number of inversion at $`a` is
$`\|a^{-1}\|^2 \|a\| / \|a^{-1}\| = \|a\| \|a^{-1}\|`, the condition number
{name}`TauCeti.conditionNumber` of $`a`.

## Main results

* {forward}`TauCeti.relativeCondition_ringInverse`: the relative condition number of
  {name}`Ring.inverse` at $`a` in a C⋆-ring that is a normed algebra with summable geometric series
  is {name}`TauCeti.conditionNumber` of $`a`.

## References

* N. J. Higham, _Functions of Matrices: Theory and Computation_, SIAM, 2008, Theorem 3.1,
  p. 56 (Rice's formula).
-/

public section

open ContinuousLinearMap

namespace TauCeti

/-- The relative condition number of inversion at an element {lean}`a` of a C⋆-ring that is a normed
algebra with summable geometric series over a densely normed field {lean}`𝕜` is the condition number
$`\|a\| \|a^{-1}\|`. At a non-unit both sides are $`0`. -/
theorem relativeCondition_ringInverse (𝕜 : Type*) {R : Type*} [DenselyNormedField 𝕜]
    [NormedRing R] [StarRing R] [CStarRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]
    (a : R) : relativeCondition Ring.inverse a = ENNReal.ofReal (conditionNumber a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [(relativeCondition_eq (hasFDerivAt_ringInverse (𝕜 := 𝕜) u)).2, norm_neg,
      opNorm_mulLeftRight_apply_apply_self, conditionNumber_def, Ring.inverse_unit]
    congr 1
    rcases (norm_nonneg (↑u⁻¹ : R)).eq_or_lt with h | h
    · rw [← h]
      simp
    · field_simp
  · rw [conditionNumber_of_not_isUnit ha, ENNReal.ofReal_zero]
    exact relativeCondition_eq_zero_of_norm_eq_zero (by rw [Ring.inverse_non_unit a ha, norm_zero])

end TauCeti
