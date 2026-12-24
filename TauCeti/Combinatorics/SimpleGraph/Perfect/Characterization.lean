/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

import TauCeti.Combinatorics.SimpleGraph.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Lovász's characterization of perfect graphs

A graph $`G` is perfect if and only if every finite set $`s` of vertices satisfies
$`\#s \le \alpha(G[s]) \cdot \omega(G[s])`, where $`\alpha` is the independence number and $`\omega`
is the clique number.

Necessity is {name}`SimpleGraph.IsPerfect.natCard_le_indepNum_mul_cliqueNum`: an $`\omega`-colouring
of a perfect graph splits it into $`\omega` independent sets. Sufficiency reduces, by deleting one
vertex at a time, to Gasparian's bound
{name}`SimpleGraph.IsMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard` on minimal imperfect
graphs.

## Main statements

* {forward}`SimpleGraph.isPerfect_iff_card_le_indepNum_mul_cliqueNum`,
  {forward}`SimpleGraph.isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum`: Lovász's
  characterization.

## References

* L. Lovász, _A characterization of perfect graphs_, J. Combin. Theory Ser. B *13* (1972),
  95–98.
* R. Diestel, _Graph Theory_, sixth edition, Graduate Texts in Mathematics 173, Springer, 2025,
  Section 5.5, Theorem 5.5.6, pp. 144–145.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- *Lovász's characterization of perfect graphs*: {lean}`G` is perfect if and only if every finite
set $`s` of vertices satisfies $`\#s \le \alpha(G[s]) \cdot \omega(G[s])`. -/
theorem isPerfect_iff_card_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Finset V,
      #s ≤ (G.induce (s : Set V)).indepNum * (G.induce (s : Set V)).cliqueNum := by
  classical
  refine ⟨fun hG s ↦ ?_, fun h ↦ isPerfect_def.2 fun s ↦ ?_⟩
  · simpa using (hG.induce (s : Set V)).natCard_le_indepNum_mul_cliqueNum
  -- by induction on `s`, deleting one vertex at a time, every `G[s]` is perfect
  suffices hs : (G.induce (s : Set V)).IsPerfect from hs.chromaticNumber_eq_cliqueNum
  induction s using Finset.eraseInduction with | H s ih
  by_contra hnp
  -- otherwise `G[s]` is minimal imperfect, against Gasparian's bound
  have hmin : (G.induce (s : Set V)).IsMinimalImperfect := by
    refine isMinimalImperfect_iff_forall_compl_singleton.2 ⟨hnp, fun v ↦ ?_⟩
    refine ((Embedding.induce _).isoInduceImage _).isPerfect_iff.2
      ((ih v (mem_coe.1 v.property)).induce_of_subset ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact mem_erase.2 ⟨Subtype.coe_ne_coe.2 (Set.mem_compl_singleton_iff.1 hw), w.property⟩
  exact (h s).not_gt (by simpa using hmin.indepNum_mul_cliqueNum_lt_natCard)

/-- *Lovász's characterization of perfect graphs* over arbitrary sets of vertices: {lean}`G` is
perfect if and only if every set $`s` of vertices satisfies
$`\operatorname{Nat.card}(s) \le \alpha(G[s]) \cdot \omega(G[s])`
(trivially when $`s` is infinite, since then {forward_lean}`Nat.card s = 0`). -/
theorem isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Set V, Nat.card s ≤ (G.induce s).indepNum * (G.induce s).cliqueNum :=
  ⟨fun hG s ↦ (hG.induce s).natCard_le_indepNum_mul_cliqueNum,
    fun h ↦ isPerfect_iff_card_le_indepNum_mul_cliqueNum.2 fun s ↦ by simpa using h s⟩

end SimpleGraph
