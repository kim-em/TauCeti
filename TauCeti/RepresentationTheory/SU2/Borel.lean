/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.RepresentationTheory.SU2.Basic

set_option doc.verso true

/-!
# The Borel structure of $`\operatorname{SU}(2)`

$`\operatorname{SU}(2)` carries the subspace topology of the $`2 \times 2` complex matrices, which
makes it a compact Hausdorff topological group ({module}`TauCeti.RepresentationTheory.SU2.Basic`),
but no measurable structure comes with it. This file equips it with its Borel σ-algebra, which is
what lets the Haar measure of a compact group -- and with it the $`L^2` theory of
the TauCeti/RepresentationTheory/Compact/ directory -- be applied to $`\operatorname{SU}(2)`.

The σ-algebra is taken to be {name}`borel` of $`\operatorname{SU}(2)` by definition, so the
{name}`MeasurableSpace` and {name}`BorelSpace` instances agree by construction and no compatibility
lemma is needed.
-/

public section

namespace TauCeti

namespace SU2

/-- $`\operatorname{SU}(2)` carries its Borel σ-algebra, the measurable structure Haar measure
needs. -/
noncomputable instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

end SU2

end TauCeti
