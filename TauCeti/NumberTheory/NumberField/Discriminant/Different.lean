/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of the inverse different

The inverse different $`\mathfrak{D}_K^{-1}` of a number field $`K`, the trace dual of
$`\mathcal{O} K`, has absolute norm $`|D_K|^{-1}`, since the different $`\mathfrak{D}_K` has norm
$`|D_K|` (Mathlib's {name}`NumberField.absNorm_differentIdeal`).

## Main declarations

* {forward}`NumberField.absNorm_dual_one`: $`N(\mathfrak{D}_K^{-1}) = |D_K|^{-1}`.

## Provenance

Factored out of the proof of
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.FundamentalDomain")}`TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele`,
which is ported from the source's fundamental-domain lemma for the real adeles in
[src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean][SiegelClassSum] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[SiegelClassSum]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open scoped nonZeroDivisors

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different of a number field {lean}`K`, the trace dual of {lean}`𝓞 K`, has absolute
norm $`|D_K|^{-1}`. -/
theorem absNorm_dual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      (|discr K| : ℚ)⁻¹ := by
  rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K (𝓞 K)]
  simp

end NumberField
