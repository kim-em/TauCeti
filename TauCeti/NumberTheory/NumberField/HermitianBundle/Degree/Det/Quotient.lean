/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree along a saturated sub-bundle

Let {forward_lean}`Ē` be a hermitian vector bundle over $`\operatorname{Spec} \mathcal{O} K` and
$`F \subset E` a saturated submodule ($`E / F` torsion-free), with the restricted metric on $`F` and
the quotient metric on $`E / F`. The Arakelov degree of a bundle is the degree of its determinant
line ({name}`TauCeti.HermitianBundle.degree`), so the isometry
$`\det F \otimes \det(\bar{E} / F) \simeq \det \bar{E}`
({name}`TauCeti.HermitianBundle.isometryEquivDetQuotient`) and additivity of the degree on tensor
products of lines give $`\widehat{\deg}(\bar{E}) = \widehat{\deg}(F) + \widehat{\deg}(\bar{E} / F)`
({forward}`TauCeti.HermitianBundle.degree_eq_add`), the additivity of the Arakelov degree on the
exact sequence $`0 \to F \to \bar{E} \to \bar{E} / F \to 0`.

## Main results

* {forward}`TauCeti.HermitianBundle.degree_eq_add`:
  $`\widehat{\deg}(\bar{E}) = \widehat{\deg}(F) + \widehat{\deg}(\bar{E} / F)`.
* {forward}`TauCeti.HermitianBundle.normalizedDegree_eq_add`: the same for the normalized degree.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)
  (F : Submodule (𝓞 K) Ē) [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- *Additivity of the degree along a saturated sub-bundle*: for the exact sequence
$`0 \to F \to \bar{E} \to \bar{E} / F \to 0` with the restricted and quotient metrics,
$`\widehat{\deg}(\bar{E}) = \widehat{\deg}(F) + \widehat{\deg}(\bar{E} / F)`. -/
theorem degree_eq_add : Ē.degree = (Ē.ofSubmodule F).degree + (Ē.quotient F).degree := by
  rw [degree_def (Ē.ofSubmodule F), degree_def (Ē.quotient F), ← HermitianMetric.lineDegree_tmul]
  exact Ē.degree_eq_lineDegree_of_isometryEquiv (Ē.isometryEquivDetQuotient F).symm

/-- *Additivity of the normalized degree along a saturated sub-bundle*. -/
theorem normalizedDegree_eq_add :
    Ē.normalizedDegree = (Ē.ofSubmodule F).normalizedDegree + (Ē.quotient F).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, normalizedDegree_def, Ē.degree_eq_add F, add_div]

end TauCeti.HermitianBundle
