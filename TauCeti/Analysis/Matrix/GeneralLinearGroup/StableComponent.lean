/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable component group of $`\mathbb{C}`

Every $`\operatorname{GL}_n(\mathbb{C})` is path connected, so the stable identity component of
$`\operatorname{GL}_{\infty}(\mathbb{C})` is the whole group and the stable component group
$`\operatorname{GL}_{\infty}(\mathbb{C}) / \operatorname{GL}_{\infty}(\mathbb{C})_0` is trivial.
Since algebraic $`K_1(\mathbb{C}) = \mathbb{C}^x` is not trivial, the comparison
{name}`TauCeti.AlgebraicK1.toStableComponentGroup` of algebraic $`K_1` with the stable component
group is not injective in general.

## Main results

* {forward}`TauCeti.StableGeneralLinearGroup.identityComponent_complex`: the stable identity
  component of $`\operatorname{GL}_{\infty}(\mathbb{C})` is everything.
* The {name}`Subsingleton` instance on {lean}`TauCeti.StableComponentGroup ℂ`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Example 1.5.2.
-/

public section

namespace TauCeti

/-! ## Complex matrices -/

/-- The stable identity component of $`\operatorname{GL}_{\infty}(\mathbb{C})` is the whole group,
since every $`\operatorname{GL}_n(\mathbb{C})` is connected. -/
@[simp]
theorem StableGeneralLinearGroup.identityComponent_complex :
    identityComponent ℂ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  exact of_mem_identityComponent (by simp)

/-- The stable component group of $`\mathbb{C}` is trivial, although algebraic
$`K_1(\mathbb{C}) = \mathbb{C}^x` is not. -/
instance : Subsingleton (StableComponentGroup ℂ) where
  allEq x y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact QuotientGroup.eq.2 (by simp)

end TauCeti
