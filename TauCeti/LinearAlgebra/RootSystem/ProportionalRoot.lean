/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Proportional roots

If two roots of a finite root pairing are proportional, $`\alpha = t \cdot \beta`, then their
coroots are proportional in the other direction, $`\beta^\vee = t \cdot \alpha^\vee` (Mathlib's
{name}`RootPairing.coroot_eq_smul_coroot_iff`), and so the two roots have the same reflection. In a
nonreduced root pairing this identifies the reflections at $`\alpha` and $`2\alpha`.

## Main results

* {forward}`RootPairing.reflection_eq_of_root_eq_smul`: proportional roots have the same reflection.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Proportional roots have the same reflection: if $`\alpha = t \cdot \beta`, then the coroot of
$`\beta` is {lean}`t` times that of $`\alpha`, and $`s_{\alpha} = s_{\beta}`. -/
theorem reflection_eq_of_root_eq_smul [Finite ι] [HasUniqueDiv M] [HasUniqueDiv N] {i j : ι}
    {t : R} (h : P.root i = t • P.root j) : P.reflection i = P.reflection j := by
  have hc : P.coroot j = t • P.coroot i := coroot_eq_smul_coroot_iff.mpr h
  ext x
  simp [reflection_apply, coroot', h, hc, smul_smul, mul_comm]

end RootPairing
