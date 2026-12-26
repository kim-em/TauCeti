/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
public import TauCeti.RingTheory.LocalRing.UnitFiltration
import scripts.DocRoles

set_option doc.verso true

/-!
# Interaction between the ramification filtration and the unit filtration of a local ring

Let a group $`G` act by ring automorphisms on a commutative local ring $`S`. This file records the
compatibility between the ramification filtration $`\operatorname{ramificationGroup}(G, S)` and
the unit filtration {name}`TauCeti.IsLocalRing.unitFiltration` of $`S`.

## Main results

* {forward}`TauCeti.IsLocalRing.unitsMap_div_mem_unitFiltration_succ`: an element of the $`i`-th
  ramification group moves every unit of a local ring by a factor in $`U_{i+1}`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §2.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

section Action

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- For an element {lean}`σ` in the {lean}`i`-th ramification group of a local ring {lean}`S` and
any unit $`u : S^x`, the ratio $`(\sigma \cdot u) / u` lies one step deeper in the unit filtration,
in {lean}`unitFiltration S (i + 1)`.
-/
theorem unitsMap_div_mem_unitFiltration_succ {i : ℕ} {σ : G}
    (hσ : σ ∈ ramificationGroup G S (i : ℤ)) (u : Sˣ) :
    Units.map (MulSemiringAction.toRingHom G S σ).toMonoidHom u / u ∈
      unitFiltration S (i + 1) := by
  rw [mem_unitFiltration_iff, div_eq_mul_inv]
  have hsub :
      ((Units.map (MulSemiringAction.toRingHom G S σ).toMonoidHom u * u⁻¹ : Sˣ) : S) - 1 =
        (σ • (u : S) - (u : S)) * (u⁻¹ : Sˣ) := by
    simp [sub_mul]
  rw [hsub]
  exact Ideal.mul_mem_right _ _ (mem_ramificationGroup_natCast_iff.mp hσ (u : S))

end Action

end TauCeti.IsLocalRing
