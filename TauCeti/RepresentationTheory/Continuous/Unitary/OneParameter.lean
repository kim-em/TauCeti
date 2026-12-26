/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.RepresentationTheory.Continuous.OneParameter.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary representations of the real line as unitary C₀-groups

When $`\pi` is a strongly continuous complex unitary representation of {lean}`Multiplicative ℝ`, its
one-parameter group {name}`ContRepresentation.toStronglyContinuousGroup` is unitary,
{forward}`ContRepresentation.IsUnitary.isUnitary_toStronglyContinuousGroup`. This makes the
generator theory of unitary groups, in particular the self-adjoint Stone generator
{name (full := TauCeti.Semigroups.StronglyContinuousGroup.stoneGenerator)}`StronglyContinuousGroup.stoneGenerator`
with $`\pi(\operatorname{ofAdd}(t)) = \exp(i(t, H))`, available for unitary representations of
$`\mathbb{R}`.
-/

public section

open TauCeti.Semigroups
open scoped InnerProductSpace

namespace ContRepresentation

/-- The one-parameter group of a strongly continuous unitary representation of $`\mathbb{R}` is
unitary. -/
theorem IsUnitary.isUnitary_toStronglyContinuousGroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ (Multiplicative ℝ) H} (hπ : π.IsUnitary)
    (hc : ∀ v, Continuous fun g => π g v) : (π.toStronglyContinuousGroup hc).IsUnitary :=
  .intro fun t v w => by simpa using hπ.inner_map_map (Multiplicative.ofAdd t) v w

end ContRepresentation
