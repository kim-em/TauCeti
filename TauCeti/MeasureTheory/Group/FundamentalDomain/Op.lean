/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

set_option doc.verso true

/-!
# Fundamental domains for left and right translation in a commutative group

In a commutative group, left and right translation by an element of a subgroup $`\Gamma` are the
same map, so a set is a fundamental domain for $`\Gamma` acting by left translation exactly when it
is one for $`\Gamma^{\mathrm{op}}` acting by right translation. Mathlib's quotient measure API
({name (full := MeasureTheory.QuotientMeasureEqMeasurePreimage)}`QuotientMeasureEqMeasurePreimage`)
asks for the second form, while fundamental domains of lattices
({name (scope := "Mathlib.Algebra.Module.ZLattice.Basic")}`ZLattice.isAddFundamentalDomain`) come in
the first.
-/

public section

namespace MeasureTheory

/-- In a commutative group, a set is a fundamental domain for right translation by a subgroup
{lean}`Γ` exactly when it is one for left translation by {lean}`Γ`. -/
@[to_additive isAddFundamentalDomain_op_iff /-- In an additive commutative group, a set is a
fundamental domain for right translation by a subgroup {lean}`Γ` exactly when it is one for left
translation by {lean}`Γ`. -/]
theorem isFundamentalDomain_op_iff {G : Type*} [CommGroup G] [MeasurableSpace G]
    {Γ : Subgroup G} {s : Set G} {μ : Measure G} :
    IsFundamentalDomain Γ.op s μ ↔ IsFundamentalDomain Γ s μ :=
  ⟨fun h ↦ h.preimage_of_equiv (MeasurePreserving.id μ).quasiMeasurePreserving
      Γ.equivOp.symm.bijective fun _ _ ↦ mul_comm _ _,
    fun h ↦ h.preimage_of_equiv (MeasurePreserving.id μ).quasiMeasurePreserving
      Γ.equivOp.bijective fun _ _ ↦ mul_comm _ _⟩

end MeasureTheory
