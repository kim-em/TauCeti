/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Basis.RangeSpan
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer span of the standard basis

For a ring $`R` and a finite index type $`\iota`, the $`\mathbb{Z}`-span of the standard basis
{name}`Pi.basisFun` of $`\iota \to R` is the set of vectors with integer coordinates: the range of
the coordinatewise cast, the additive monoid homomorphism
$`(\iota \to \mathbb{Z}) \to (\iota \to R)` obtained as {name}`AddMonoidHom.compLeft` of
{name}`Int.castAddHom`. For $`R = \mathbb{R}` this
is the standard lattice $`\mathbb{Z}^{\iota}` in $`\mathbb{R}^{\iota}`.

## Main statements

* {forward}`Pi.coe_span_int_basisFun`: the $`\mathbb{Z}`-span of {name}`Pi.basisFun` is the range of
  the coordinatewise cast from $`\iota \to \mathbb{Z}`.
-/

public section

namespace Pi

variable (R ι : Type*) [Ring R] [Finite ι]

/-- The $`\mathbb{Z}`-span of the standard basis of $`\iota \to R` consists of the vectors with
integer coordinates: it is the range of the coordinatewise cast $`\iota \to \mathbb{Z}` to
$`\iota \to R`. -/
theorem coe_span_int_basisFun :
    (Submodule.span ℤ (Set.range (Pi.basisFun R ι)) : Set (ι → R)) =
      Set.range ((Int.castAddHom R).compLeft ι) := by
  ext x
  simp [(Pi.basisFun R ι).mem_span_range_iff_forall_repr_mem, Classical.skolem, funext_iff]

end Pi
