/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Product measures and splittings of the coordinates

A bijection $`e : \iota \oplus \iota' \simeq \kappa` splits the coordinates of $`A^{\kappa}` into
two groups. Joining a vector indexed by $`\iota` and one indexed by $`\iota'` along $`e` is the map
$`(x, y) \mapsto \operatorname{Sum.elim}(x, y) \circ e^{-1}`. It is the composite of the measurable
equivalences given by the inverse of {name}`MeasurableEquiv.sumPiEquivProdPi`, the case of
$`\kappa = \iota \oplus \iota'`, and by {name}`MeasurableEquiv.arrowCongr'` applied to $`e` and the
identity of $`A`, the reindexing along $`e`
({forward}`MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr'`). It carries the product of
the product measures of the two groups to the product measure of $`A^{\kappa}`
({name (scope := "TauCeti.MeasureTheory.Constructions.Pi")}`MeasureTheory.measurePreserving_sumElim_comp_symm`,
in {module -checked}`TauCeti.MeasureTheory.Constructions.Pi`).
-/

public section

/-- The composite of the measurable equivalences that join two groups of coordinates and reindex
them along $`e : \iota \oplus \iota' \simeq \kappa` is the map
{lean}`fun ((x, y) : (ι → A) × (ι' → A)) ↦ Sum.elim x y ∘ e.symm`. -/
theorem MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr' {ι ι' κ A : Type*}
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) :
    ⇑((sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ A).symm.trans (arrowCongr' e (.refl A))) =
      fun p ↦ Sum.elim p.1 p.2 ∘ e.symm := by
  have h := coe_arrowCongr'_symm_refl (β := A) e.symm
  rw [Equiv.symm_symm] at h
  ext p k
  obtain ⟨i | i, rfl⟩ := e.surjective k <;> simp [h, coe_sumPiEquivProdPi_symm]
