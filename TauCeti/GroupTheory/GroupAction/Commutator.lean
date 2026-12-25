/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commutator
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutators acting on a map by scalars

Let a group $`G` act on a type $`X`, and let $`K` act on a type $`Y` by commuting scalar actions,
$`a \cdot b \cdot y = b \cdot a \cdot y`. If $`g` and $`h` transform a map $`L : X \to Y` by
scalars, $`L (g \cdot x) = z_g \cdot L x` and $`L (h \cdot x) = z_h \cdot L x`, then their
commutator fixes it: $`L (\lbrack g, h \rbrack \cdot x) = L x`. Applying the two laws to
$`g h g^{-1} h^{-1} \cdot x` gives $`z_g \cdot z_h \cdot L (g^{-1} \cdot h^{-1} \cdot x)`; swapping
the two scalars and applying the laws backwards to $`g \cdot g^{-1}` and $`h \cdot h^{-1}` returns
$`L x`. No inverse scalars are needed.

## Main results

* {forward}`TauCeti.apply_commutatorElement_smul_of_eq_smul`: a commutator of elements transforming
  a map by scalars fixes it.

## References

Extracted from the proof of the source's auxiliary lemma on the zero term at omega in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open scoped commutatorElement

namespace TauCeti

variable {G X Y K : Type*} [Group G] [MulAction G X] [SMul K Y] [SMulCommClass K K Y]

/-- Let {lean}`K` act on {lean}`Y` by commuting scalar actions. If {lean}`g` and {lean}`h` transform
a map $`L : X \to Y` by scalars, $`L (g \cdot x) = z_g \cdot L x` and
$`L (h \cdot x) = z_h \cdot L x`, then the commutator {lean}`⁅g, h⁆` fixes it:
{lean}`L (⁅g, h⁆ • x) = L x`. -/
theorem apply_commutatorElement_smul_of_eq_smul {L : X → Y} {g h : G} {zg zh : K}
    (hg : ∀ x, L (g • x) = zg • L x) (hh : ∀ x, L (h • x) = zh • L x) (x : X) :
    L (⁅g, h⁆ • x) = L x := by
  simp only [commutatorElement_def, mul_smul, hg, hh]
  -- `z_g • z_h • L (g⁻¹ • h⁻¹ • x)`: swap the scalars and undo `g` and `h`
  rw [smul_comm, ← hg, smul_inv_smul, ← hh, smul_inv_smul]

end TauCeti
