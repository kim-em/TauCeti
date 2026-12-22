/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer vectors up to constant shifts

Let $`S` be a set of integer vectors $`R \to \mathbb{Z}` that is stable under adding constant
vectors, and let $`H` be a subgroup containing the difference of any two vectors of $`S` that agree
at a chosen coordinate $`b(z)`. Then any two vectors of $`S` differ by an element of $`H` plus a
constant vector: shifting one of them by the difference of their values at $`b(z)` makes them agree
there.

For a singly pointed Heegaard diagram, $`S` is a class of domains with given corners, closed under
adding copies of the whole surface, $`b` picks the region of the basepoint, and $`H` is a subgroup
of periodic domains; this gives the classes of these domains up to copies of the whole surface.

## Main results

* {forward}`TauCeti.sub_mem_sup_zmultiples_one`: two vectors of $`S` differ by an element of
  $`H \sqcup \mathbb{Z} \cdot 1`.
-/

public section

namespace TauCeti

/-- Let {lean}`S` be a predicate on integer vectors $`R \to \mathbb{Z}` preserved by adding constant
vectors $`k \cdot 1`, and {lean}`H` a subgroup containing $`E - D` whenever {lean}`D` and {lean}`E`
satisfy {lean}`S` and agree at the coordinates $`b(z)`, where there is at most one index $`z`. Then
$`E - D \in H \sqcup \mathbb{Z} \cdot 1` for any {lean}`D` and {lean}`E` satisfying {lean}`S`:
$`E - (D + k \cdot 1) \in H` for $`k = E(b(z)) - D(b(z))`. -/
theorem sub_mem_sup_zmultiples_one {R B : Type*} [Subsingleton B] (b : B → R)
    {H : AddSubgroup (R → ℤ)} {S : (R → ℤ) → Prop} (hS : ∀ D, S D → ∀ k : ℤ, S (D + k • 1))
    (hH : ∀ D E, S D → S E → (∀ z, E (b z) = D (b z)) → E - D ∈ H) {D E : R → ℤ}
    (hD : S D) (hE : S E) : E - D ∈ H ⊔ AddSubgroup.zmultiples 1 := by
  by_cases hB : IsEmpty B
  · exact AddSubgroup.mem_sup_left (hH D E hD hE hB.elim)
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hB
  set k := E (b z₀) - D (b z₀)
  -- `D + k • 1` satisfies `S` and agrees with `E` at the coordinate `b z₀`.
  have hsub := hH _ E (hS D hD k) hE fun z => by
    rw [Subsingleton.elim z z₀]
    simp [k]
  have hE' : E - D = (E - (D + k • 1)) + k • 1 := by abel
  rw [hE']
  exact add_mem (AddSubgroup.mem_sup_left hsub)
    (AddSubgroup.mem_sup_right (zsmul_mem (AddSubgroup.mem_zmultiples 1) k))

end TauCeti
