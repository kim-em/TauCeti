/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

set_option doc.verso true

/-!
# Homogeneous symmetric functions and their specializations

The ring $`\Lambda_R` of symmetric functions over a commutative semiring $`R` is the direct sum of
its homogeneous components $`\Lambda^n`. As a submodule of $`\Lambda_R`, the component of degree
$`n` is the summand {name}`DirectSum.summand` at $`n` of the family
{name}`TauCeti.stableSymmetricSubmodule`. This file shows that membership in it can be tested in
finite alphabets.

## Main results

* {name}`TauCeti.SymmetricFunction.mem_summand_iff_forall_isHomogeneous_specialization`: a
  symmetric function has degree $`n` exactly when all its specializations to finitely many
  variables are homogeneous of degree $`n`.

## Implementation notes

This file is separate from {module}`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra`,
where the specializations are defined, because the statement needs {name}`DirectSum.summand` and
hence a public import of the namespace TauCeti.DirectSum, which makes
{syntax command}`open DirectSum` ambiguous inside {syntax command}`namespace TauCeti` in every file
that imports it.
-/

public section

open MvPolynomial

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- *Homogeneity is detected in finite alphabets*: a symmetric function has degree {lean}`n` exactly
when all its specializations to finitely many variables are homogeneous of degree {lean}`n`. -/
theorem mem_summand_iff_forall_isHomogeneous_specialization {x : SymmetricFunction R} :
    x ∈ DirectSum.summand R (fun k => stableSymmetricSubmodule R k) n ↔
      ∀ d, (specialization R d x).IsHomogeneous n := by
  rw [DirectSum.mem_summand]
  refine ⟨?_, fun h => ⟨x n, ext_specialization fun d => ?_⟩⟩
  · rintro ⟨f, rfl⟩ d
    rw [specialization_of]
    exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).2
  · rw [specialization_of, ← homogeneousComponent_specialization,
      homogeneousComponent_eq_self (h d)]

end TauCeti.SymmetricFunction
