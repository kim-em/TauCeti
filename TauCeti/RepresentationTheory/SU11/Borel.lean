/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.RepresentationTheory.SU11.Basic
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
public import TauCeti.Topology.Bases
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel structure of $`\operatorname{SU}(1,1)`

$`\operatorname{SU}(1,1)` carries the subspace topology of $`\operatorname{SL}(2, \mathbb{C})`,
which makes it a topological group ({module}`TauCeti.RepresentationTheory.SU11.Basic`), but no
measurable structure comes with it. This file equips it with its Borel σ-algebra, on which Haar
measures of $`\operatorname{SU}(1,1)` live.

$`\operatorname{SU}(1,1)` is second countable, as a subspace of $`\operatorname{SL}(2, \mathbb{C})`
(by the instances {name}`Matrix.SpecialLinearGroup.instSecondCountableTopology` and
{name}`Subtype.instSecondCountableTopology`), so its Borel σ-algebra makes multiplication and
inversion measurable and the Borel σ-algebra of {forward_lean (ns := TauCeti.SU11)}`SU11 × SU11` is
the product σ-algebra.

The σ-algebra is taken to be {forward_lean (ns := TauCeti.SU11)}`borel SU11` by definition, so the
{name}`MeasurableSpace` and {name}`BorelSpace` instances agree by construction and no compatibility
lemma is needed.
-/

public section

namespace TauCeti

namespace SU11

/-- $`\operatorname{SU}(1,1)` carries its Borel σ-algebra. -/
noncomputable instance : MeasurableSpace SU11 := borel SU11

/-- The measurable sets of $`\operatorname{SU}(1,1)` are its Borel sets. -/
instance : BorelSpace SU11 := ⟨rfl⟩

end SU11

end TauCeti
