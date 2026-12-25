/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
import TauCeti.Probability.Kernel.CondDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain rule for the conditional entropy of standard-Borel labels

For standard-Borel labels $`a`, $`a'` and a label $`b`, the conditional distribution of the pair
$`(a, a')` given $`b` is the composition-product of the conditional distribution of $`a` given $`b`
with that of $`a'` given $`(b, a)` ({name}`ProbabilityTheory.condDistrib_pair_ae_eq_compProd`).
Evaluated at the atom $`\{(a(x), a'(x))\}` it is the product of the two atom probabilities, and
information is additive on products ({name}`TauCeti.atomInformation_mul`), so

$`H((a, a') \mid b) = H(a \mid b) + H(a' \mid (b, a))`

({forward}`TauCeti.conditionalLabelEntropy_pair_eq_add`), in $`[0, \infty]`, with zero-probability
atoms counted as infinite information on both sides.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y Y' Z : Type*} {mX : MeasurableSpace X} [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y'] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {a' : X → Y'} {b : X → Z}

/-- *Chain rule.* For standard-Borel labels {lean}`a`, {lean}`a'` and a label {lean}`b`,
$`H((a, a') \mid b) = H(a \mid b) + H(a' \mid (b, a))`. -/
theorem conditionalLabelEntropy_pair_eq_add (ha : AEMeasurable a μ) (ha' : AEMeasurable a' μ)
    (hb : AEMeasurable b μ) :
    conditionalLabelEntropy μ (fun x ↦ (a x, a' x)) b =
      conditionalLabelEntropy μ a b + conditionalLabelEntropy μ a' (fun x ↦ (b x, a x)) := by
  rw [conditionalLabelEntropy_eq_of_ae_eq hb (condDistrib_pair_ae_eq_compProd ha ha' hb).symm,
    conditionalLabelEntropy_def, conditionalLabelEntropy_def, ← lintegral_add_left']
  · refine lintegral_congr fun x ↦ ?_
    rw [← Set.singleton_prod_singleton, Kernel.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _), lintegral_singleton, mul_comm, atomInformation_mul prob_le_one
      prob_le_one]
  · exact aemeasurable_atomInformation_condDistrib ha hb

end TauCeti
