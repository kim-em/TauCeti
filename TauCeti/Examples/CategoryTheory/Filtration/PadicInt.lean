/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the $`\mathcal{l}`-adic filtration of $`\mathbb{Z}_{\mathcal{l}}` is complete

The $`\mathcal{l}`-adic filtration
$`\operatorname{adicFiltration}((\mathcal{l}), \mathbb{Z}_{\mathcal{l}})`, with
$`F^p = \mathcal{l}^p \mathbb{Z}_{\mathcal{l}}` ($`p \ge 0`, and $`\mathbb{Z}_{\mathcal{l}}` for
$`p \le 0`), of the $`\mathcal{l}`-adic integers is complete
({forward (full := TauCeti.Examples.PadicIntFiltration.isComplete_adicFiltration_padicInt)}`isComplete_adicFiltration_padicInt`):
the ideal $`(\mathcal{l})` is the maximal ideal of $`\mathbb{Z}_{\mathcal{l}}`
({name}`PadicInt.maximalIdeal_eq_span_p`), for which Mathlib's $`\mathbb{Z}_{\mathcal{l}}` is
adically complete. The same filtration $`\operatorname{adicFiltration}((\mathcal{l}), \mathbb{Z})`
of $`\mathbb{Z}` is exhaustive and separated but not complete
({name (scope := "TauCeti.Examples.CategoryTheory.Filtration.Decreasing")}`TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration`).
-/

public section

open CategoryTheory

namespace TauCeti.Examples.PadicIntFiltration

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- *The {lean}`ℓ`-adic filtration of $`\mathbb{Z}_{\mathcal{l}}` is complete.* -/
theorem isComplete_adicFiltration_padicInt :
    (FilteredObject.adicFiltration (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ]).IsComplete := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact FilteredObject.isComplete_adicFiltration _ _

end TauCeti.Examples.PadicIntFiltration
