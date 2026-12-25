/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Basic
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import scripts.DocRoles

set_option doc.verso true

/-!
# The root span and the coweights killed by every root

A coweight $`z` of a root pairing is killed by every root, $`\langle\alpha, z\rangle = 0`, exactly
when it lies in the central kernel {name}`RootPairing.corootKer` of the flipped pairing
{name}`RootPairing.flip`. Such a coweight pairs to zero with the whole root span.

## Main results

* {forward}`RootPairing.toLinearMap_apply_eq_zero_of_mem_rootSpan`: the root span pairs to zero with
  every coweight killed by the roots.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {z : N}

/-- *The root span pairs to zero with a coweight killed by every root.* -/
theorem toLinearMap_apply_eq_zero_of_mem_rootSpan (hz : z ∈ P.flip.corootKer) {y : M}
    (hy : y ∈ P.rootSpan R) : P.toLinearMap y z = 0 := by
  rw [corootKer_def, ← P.flip.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot'] at hz
  obtain ⟨φ, hφ, rfl⟩ := hz
  simpa using (Submodule.mem_dualAnnihilator φ).mp hφ y hy

end RootPairing
