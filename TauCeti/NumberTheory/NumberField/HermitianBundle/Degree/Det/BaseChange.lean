/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a hermitian vector bundle under base change

Let $`L/K` be a finite extension of number fields and {forward_lean}`Ē` a hermitian vector bundle
over $`\operatorname{Spec} \mathcal{O} K`. The Arakelov degree of {forward_lean}`Ē` is the degree of
its determinant line ({name}`TauCeti.HermitianBundle.degree`). The determinant commutes
isometrically with base change ({name}`TauCeti.HermitianBundle.isometryEquivDetBaseChange`), and the
degree of a line is multiplied by $`[L : K]` under base change
({name}`TauCeti.HermitianMetric.lineDegree_baseChange`), so
$`\widehat{\deg}(\bar{E}_{\mathcal{O}_L}) = [L : K] \, \widehat{\deg}(\bar{E})`
({forward}`TauCeti.HermitianBundle.degree_baseChange`). Since
$`[L : \mathbb{Q}] = [K : \mathbb{Q}] [L : K]` and the rank is unchanged, the normalized degree
$`\widehat{\deg}(\bar{E}) / [K : \mathbb{Q}]` is invariant under base change, and the slope is
multiplied by $`[L : K]`.

## Main results

* {forward}`TauCeti.HermitianBundle.degree_baseChange`:
  $`\widehat{\deg}(\bar{E}_{\mathcal{O}_L}) = [L : K] \, \widehat{\deg}(\bar{E})`.
* {forward}`TauCeti.HermitianBundle.normalizedDegree_baseChange`: the normalized degree is invariant
  under base change.
* {forward}`TauCeti.HermitianBundle.slope_baseChange`:
  $`\widehat{\mu}(\bar{E}_{\mathcal{O}_L}) = [L : K] \, \widehat{\mu}(\bar{E})` in positive rank.

## References

* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616,
  §1.2 (Remarque), p. 27.
* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73,
  §3, p. 354.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (Ē : HermitianBundle.{u, v} K)

/-- *The degree under base change*:
$`\widehat{\deg}(\bar{E}_{\mathcal{O}_L}) = [L : K] \, \widehat{\deg}(\bar{E})`. -/
@[simp]
theorem degree_baseChange : (Ē.baseChange (L := L)).degree = Module.finrank K L * Ē.degree := by
  rw [(Ē.baseChange (L := L)).degree_eq_lineDegree_of_isometryEquiv
    Ē.isometryEquivDetBaseChange.symm, degree_def]
  -- The bundle `Ē.det.baseChange` stores the carrier `𝓞 L ⊗[𝓞 K] det Ē`, its module instances
  -- and the metric `Ē.det.metric.baseChange`; these are by definition the data used by
  -- `lineDegree_baseChange`. Rewriting the metric alone leaves the carrier instances unmatched.
  exact Ē.det.metric.lineDegree_baseChange

/-- *The normalized degree is invariant under base change*:
$`\widehat{\deg}(\bar{E}_{\mathcal{O}_L}) / [L : \mathbb{Q}] = \widehat{\deg}(\bar{E}) / [K : \mathbb{Q}]`.
-/
@[simp]
theorem normalizedDegree_baseChange :
    (Ē.baseChange (L := L)).normalizedDegree = Ē.normalizedDegree := by
  have hK : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normalizedDegree_def, normalizedDegree_def, degree_baseChange,
    ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ),
    mul_div_mul_left _ _ hK]

/-- *The slope under base change*: in positive rank,
$`\widehat{\mu}(\bar{E}_{\mathcal{O}_L}) = [L : K] \, \widehat{\mu}(\bar{E})`. -/
@[simp]
theorem slope_baseChange (hĒ : Ē.rank ≠ 0) :
    (Ē.baseChange (L := L)).slope (Ē.rank_baseChange.trans_ne hĒ) =
      Module.finrank K L * Ē.slope hĒ := by
  rw [slope_def, slope_def, degree_baseChange, rank_baseChange, mul_div_assoc]

end TauCeti.HermitianBundle
