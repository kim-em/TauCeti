/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.CrossingChange.Grading
public import TauCeti.KnotTheory.Grid.CrossingChange.UnknottingNumber
public import TauCeti.KnotTheory.Grid.Homology.Commutation.Tau
public import TauCeti.KnotTheory.Grid.Move.Tau
import TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.Equation
import TauCeti.KnotTheory.Grid.Homology.Commutation.Tau
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossing change maps, the invariant $`\tau`, and the unknotting bound

Let $`C` be a column turn at the columns $`a`, the column
{name}`TauCeti.GridDiagram.ColumnTurn.column` of $`C` and $`b = \operatorname{finRotate}(n, a)` of a
grid diagram $`G`, and let $`G' = \operatorname{swapColumns}(G, a, b)`
({name}`TauCeti.GridDiagram.swapColumns`). Write $`\Phi \colon GC^-(G) \to GC^-(G')` for the
commutation map of $`C` and $`\Psi \colon GC^-(G') \to GC^-(G)` for the commutation map of $`G'`
turning at the same columns in another row $`t`; the target of $`\Psi` is the complex of
$`\operatorname{swapColumns}(G', a, b)` ({name}`TauCeti.GridDiagram.swapColumns`), which is $`G`.
This file proves the unconditional crossing-change inequalities for $`\tau` and deduces the lower
bound $`|\tau(K)| \le u(K)` on the unknotting number of a grid knot.

The comparison along a single column turn is in
{module}`TauCeti.KnotTheory.Grid.Homology.Commutation.Tau`: if $`\Psi\Phi` is chain homotopic to
multiplication by $`p` with $`p(U, \ldots, U) = U^k`, then $`GH^-(G')` is not torsion if $`GH^-(G)`
is not
({name (full := TauCeti.GridDiagram.IsKnot.not_isTorsion_swapColumns_of_homotopy)}`GridDiagram.IsKnot.not_isTorsion_swapColumns_of_homotopy`),
and $`\tau(G')` is at most $`\tau(G)` minus the Alexander degree of $`\Phi`
({name (full := TauCeti.GridDiagram.IsKnot.tau_swapColumns_le_of_homotopy)}`GridDiagram.IsKnot.tau_swapColumns_le_of_homotopy`).

If the segments of the columns $`a` and $`b` interleave with $`O_a` on the arc of column $`b`, the
crossing change maps are the commutation map $`\Phi` turning in the row of $`O_a`, of Alexander
degree $`0`, and the commutation map $`\Psi` of $`G'` turning in the row of $`X_b`, of Alexander
degree $`-1`
({name (full := TauCeti.GridDiagram.commutationBidegree_eq_zero_of_mem_columnArc)}`GridDiagram.commutationBidegree_eq_zero_of_mem_columnArc`
and
{name (full := TauCeti.GridDiagram.commutationBidegree_eq_of_notMem_columnArc)}`GridDiagram.commutationBidegree_eq_of_notMem_columnArc`).
By the crossing-change homotopy equations
({module}`TauCeti.KnotTheory.Grid.CrossingChange.Homotopy.Equation`), $`\Psi\Phi` and $`\Phi\Psi`
are chain homotopic to multiplication by $`V_b` and $`V_a`, so
$`\tau(G) - 1 \le \tau(G') \le \tau(G)`
({forward (full := TauCeti.GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_mem_columnArc)}`GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_mem_columnArc`)
with no non-torsion assumption: the two composites show that $`GH^-(G)` and $`GH^-(G')` are torsion
together, when both invariants vanish. In the opposite cyclic order
$`\tau(G) \le \tau(G') \le \tau(G) + 1`
({forward (full := TauCeti.GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_notMem_columnArc)}`GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_notMem_columnArc`),
so $`|\tau(G') - \tau(G)| \le 1`
({forward (full := TauCeti.GridDiagram.IsKnot.abs_tau_swapColumns_sub_tau_le_one)}`GridDiagram.IsKnot.abs_tau_swapColumns_sub_tau_le_one`).
Diagonal reflection preserves $`\tau`
({name (full := TauCeti.GridDiagram.IsKnot.tau_transpose)}`GridDiagram.IsKnot.tau_transpose` in
{module}`TauCeti.KnotTheory.Grid.Homology.Tau`) and exchanges row and column cross-commutations, so
any cross-commutation changes $`\tau` by at most $`1`
({forward (full := TauCeti.GridDiagram.IsKnot.natAbs_tau_sub_le_one_of_isCrossCommutation)}`GridDiagram.IsKnot.natAbs_tau_sub_le_one_of_isCrossCommutation`).

Passing to {forward_lean (ns := TauCeti.GridLink.IsCrossingChange)}`GridLink` modulo grid moves,
$`\tau` is $`1`-Lipschitz along the crossing-change graph
({forward (full := TauCeti.GridLink.IsKnot.natAbs_tau_sub_le_edist)}`GridLink.IsKnot.natAbs_tau_sub_le_edist`).
Evaluating at the unknot over any field of characteristic two gives $`|\tau(L)| \le u(L)`
({forward (full := TauCeti.GridLink.IsKnot.natAbs_tau_le_unknottingNumber)}`GridLink.IsKnot.natAbs_tau_le_unknottingNumber`).

## Main results

* {forward}`TauCeti.GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_mem_columnArc`,
  {forward}`TauCeti.GridDiagram.IsKnot.tau_swapColumns_mem_Icc_of_notMem_columnArc`, and
  {forward}`TauCeti.GridDiagram.IsKnot.abs_tau_swapColumns_sub_tau_le_one`: *the unconditional
  crossing-change inequalities* for interleaving adjacent columns.
* {forward}`TauCeti.GridDiagram.IsKnot.natAbs_tau_sub_le_one_of_isCrossCommutation` and
  {forward}`TauCeti.GridLink.IsCrossingChange.natAbs_tau_sub_le_one`: a cross-commutation or
  crossing change changes $`\tau` by at most $`1`.
* {forward}`TauCeti.GridLink.IsKnot.natAbs_tau_sub_le_edist`: $`|\tau(L) - \tau(L')|` is bounded by
  the crossing-change graph distance.
* {forward}`TauCeti.GridLink.IsKnot.natAbs_tau_le_unknottingNumber`: *the unknotting bound*
  $`|\tau(L)| \le u(L)` over any field of characteristic two.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Sections 6.1 and 6.2: the crossing change maps, their composites, and
  the bound $`|\tau(K)| \le u(K)` (Corollary 6.2.4).
* S. Sarkar, _Grid diagrams and the Ozsváth--Szabó tau-invariant_, Math. Res. Lett. 18 (2011),
  arXiv:1011.5265: the crossing change inequality and unknotting bound from grid diagrams.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

namespace IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- *The crossing change inequality for $`\tau`.* Let the segments of the columns {lean}`a` and
$`b = \operatorname{finRotate}(n, a)` of a knot grid {lean}`G` interleave with $`O_a` on the arc of
column $`b`. Then $`\tau(G) - 1 \le \tau(G') \le \tau(G)` for
$`G' = \operatorname{swapColumns}(G, a, b)` ({name}`TauCeti.GridDiagram.swapColumns`), over every
commutative ring of characteristic two.

The crossing change maps are the commutation map $`\Phi` turning in the row of $`O_a` and the
commutation map $`\Psi` of $`G'` turning in the row of $`X_b`. Their composites $`\Psi\Phi` and
$`\Phi\Psi` are chain homotopic to multiplication by $`V_b` and $`V_a`, which bounds $`\tau` in both
directions. -/
theorem tau_swapColumns_mem_Icc_of_mem_columnArc {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) (hO : G.O a ∈ G.columnArc (finRotate n a)) :
    (hG.swapColumns a (finRotate n a)).tau K ∈ Set.Icc (hG.tau K - 1) (hG.tau K) := by
  let C : ColumnTurn n := ⟨a, G.O a, h.ne⟩
  let _ := hG.unblockedHomologyModule K
  let _ := (hG.swapColumns a (finRotate n a)).unblockedHomologyModule K
  let _ := ((hG.swapColumns a (finRotate n a)).swapColumns a
    (finRotate n a)).unblockedHomologyModule K
  have hp (c : Fin n) :
      aeval (fun _ => (Polynomial.X : Polynomial K)) (MvPolynomial.X c : MvPolynomial (Fin n) K) =
        Polynomial.X ^ 1 := by
    rw [aeval_X, pow_one]
  -- In `G'` the markings of the exchanged columns appear in the other cyclic order.
  have h' := (columnsInterleaving_swapColumns G _ _).mpr h.symm
  have hO' : (G.swapColumns a (finRotate n a)).O a ∉
      (G.swapColumns a (finRotate n a)).columnArc (finRotate n a) :=
    fun hO' => h.O_swapColumns_mem_columnArc_iff.mp hO' hO
  have hs' : (C.withTurnRow (G.X (finRotate n a))).turnRow =
      (G.swapColumns a (finRotate n a)).X a := by
    simp [swapColumns_X, GridState.swapColumns_apply]
  have hH := unblockedDifferential_crossingChangeHomotopy_add_eq_of_mem_columnArc (C := C) K h hO
    rfl rfl
  have hH' := unblockedDifferential_crossingChangeHomotopy_add_eq_of_notMem_columnArc
    (C := C.withTurnRow (G.X (finRotate n a))) (t := G.O a) K h' hO' hs'
    (by simp [C, swapColumns_O, GridState.swapColumns_apply])
  -- The commutation map back has the bidegree of multiplication by `U`.
  have hΦ := commutationBidegree_eq_zero_of_mem_columnArc C h hO rfl
  have hΨ := commutationBidegree_eq_of_notMem_columnArc (C.withTurnRow (G.X (finRotate n a))) h'
    hO' hs'
  have hΨ' := (hG.swapColumns a (finRotate n a)).not_isTorsion_swapColumns_of_homotopy K
    (C.withTurnRow (G.X (finRotate n a))) (G.O a) _ (hp a) hH'
  by_cases hT : Module.IsTorsion (Polynomial K) (G.unblockedHomology K)
  · -- Both homologies are torsion, and both invariants vanish.
    have hT' : Module.IsTorsion (Polynomial K)
        ((G.swapColumns a (finRotate n a)).unblockedHomology K) := by
      by_contra hT'
      exact (hΨ' hT') ((hG.isTorsion_unblockedHomology_swapColumns_swapColumns_iff K _ _).mpr hT)
    rw [hG.tau_eq_zero_of_isTorsion K hT,
      (hG.swapColumns a (finRotate n a)).tau_eq_zero_of_isTorsion K hT']
    simp
  · have h₁ := hG.tau_swapColumns_le_of_homotopy K C (G.X (finRotate n a)) _ (hp _) hH hT
    have h₂ := (hG.swapColumns a (finRotate n a)).tau_swapColumns_le_of_homotopy K
      (C.withTurnRow (G.X (finRotate n a))) (G.O a) _ (hp a) hH'
      (hG.not_isTorsion_swapColumns_of_homotopy K C (G.X (finRotate n a)) _ (hp _) hH hT)
    rw [hΦ, Prod.snd_zero, sub_zero] at h₁
    rw [hΨ, hG.tau_swapColumns_swapColumns, sub_neg_eq_add] at h₂
    exact ⟨by linarith, h₁⟩

/-- *The crossing change inequality for $`\tau`*, for the other crossing sign. Let the segments of
the columns {lean}`a` and $`b = \operatorname{finRotate}(n, a)` of a knot grid {lean}`G` interleave
with $`O_a` off the arc of column $`b`. Then $`\tau(G) \le \tau(G') \le \tau(G) + 1` for
$`G' = \operatorname{swapColumns}(G, a, b)` ({name}`TauCeti.GridDiagram.swapColumns`), over every
commutative ring of characteristic two. -/
theorem tau_swapColumns_mem_Icc_of_notMem_columnArc {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) (hO : G.O a ∉ G.columnArc (finRotate n a)) :
    (hG.swapColumns a (finRotate n a)).tau K ∈ Set.Icc (hG.tau K) (hG.tau K + 1) := by
  -- In `G'` the markings of the exchanged columns appear in the other cyclic order, and
  -- exchanging the columns of `G'` again returns `G`.
  have key := (hG.swapColumns a (finRotate n a)).tau_swapColumns_mem_Icc_of_mem_columnArc K
    ((columnsInterleaving_swapColumns G _ _).mpr h.symm) (h.O_swapColumns_mem_columnArc_iff.mpr hO)
  rw [hG.tau_swapColumns_swapColumns] at key
  exact ⟨key.2, by linarith [key.1]⟩

/-- *The crossing change inequality for $`\tau`*, for either crossing sign: if the segments of the
columns {lean}`a` and $`b = \operatorname{finRotate}(n, a)` of a knot grid {lean}`G` interleave,
then $`\tau` changes by at most one under the crossing change
$`G' = \operatorname{swapColumns}(G, a, b)` ({name}`TauCeti.GridDiagram.swapColumns`), over every
commutative ring of characteristic two. -/
theorem abs_tau_swapColumns_sub_tau_le_one {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) :
    |(hG.swapColumns a (finRotate n a)).tau K - hG.tau K| ≤ 1 := by
  rw [abs_sub_le_iff]
  by_cases hO : G.O a ∈ G.columnArc (finRotate n a)
  · have key := hG.tau_swapColumns_mem_Icc_of_mem_columnArc K h hO
    exact ⟨by linarith [key.2], by linarith [key.1]⟩
  · have key := hG.tau_swapColumns_mem_Icc_of_notMem_columnArc K h hO
    exact ⟨by linarith [key.2], by linarith [key.1]⟩

/-- Exchanging two cyclically adjacent interleaving columns of a knot grid changes $`\tau` by at
most $`1`. -/
theorem natAbs_tau_swapColumns_sub_le_one {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) :
    ((hG.swapColumns a (finRotate n a)).tau K - hG.tau K).natAbs ≤ 1 := by
  simpa only [Int.abs_eq_natAbs, Nat.cast_le_one] using hG.abs_tau_swapColumns_sub_tau_le_one K h

/-- A column cross-commutation between knot grids changes $`\tau` by at most $`1`. -/
theorem natAbs_tau_sub_le_one_of_isColumnCrossCommutation {H : GridDiagram n} (hH : H.IsKnot)
    (h : G.IsColumnCrossCommutation H) :
    (hH.tau K - hG.tau K).natAbs ≤ 1 := by
  rcases (isColumnCrossCommutation_iff G H).mp h with ⟨a, ha, rfl⟩
  exact hG.natAbs_tau_swapColumns_sub_le_one K ha

/-- A row cross-commutation between knot grids changes $`\tau` by at most $`1`. -/
theorem natAbs_tau_sub_le_one_of_isRowCrossCommutation {H : GridDiagram n} (hH : H.IsKnot)
    (h : G.IsRowCrossCommutation H) :
    (hH.tau K - hG.tau K).natAbs ≤ 1 := by
  have hG' : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
  have hH' : H.transpose.IsKnot := H.isKnot_transpose.mpr hH
  simpa only [tau_transpose] using hG'.natAbs_tau_sub_le_one_of_isColumnCrossCommutation K hH'
    ((isColumnCrossCommutation_transpose G H).mpr h)

/-- Any cross-commutation (row or column) between knot grids changes $`\tau` by at most $`1`. -/
theorem natAbs_tau_sub_le_one_of_isCrossCommutation {H : GridDiagram n} (hH : H.IsKnot)
    (h : G.IsCrossCommutation H) :
    (hH.tau K - hG.tau K).natAbs ≤ 1 := by
  rcases (isCrossCommutation_iff G H).mp h with h | h
  · exact hG.natAbs_tau_sub_le_one_of_isRowCrossCommutation K hH h
  · exact hG.natAbs_tau_sub_le_one_of_isColumnCrossCommutation K hH h

end IsKnot

end GridDiagram

/-! ### Crossing changes, graph distance, and the unknotting bound on grid knots -/

namespace GridLink

/-- A single crossing change between grid knots changes $`\tau` by at most $`1`. -/
theorem IsCrossingChange.natAbs_tau_sub_le_one {L L' : GridLink} (h : IsCrossingChange L L')
    (hL : L.IsKnot) (hL' : L'.IsKnot) (K : Type*) [CommRing K] [CharP K 2] :
    (hL'.tau K - hL.tau K).natAbs ≤ 1 := by
  obtain ⟨n, G, G', hcross, rfl, rfl⟩ := (isCrossingChange_iff L L').mp h
  rw [IsKnot.tau_toGridLink, IsKnot.tau_toGridLink]
  exact ((isKnot_toGridLink G).mp hL).natAbs_tau_sub_le_one_of_isCrossCommutation K
    ((isKnot_toGridLink G').mp hL') hcross

namespace IsKnot

/-- Along any walk in the crossing-change graph starting at a knot, $`\tau` changes by at most the
length of the walk. -/
theorem natAbs_tau_sub_le_walk_length {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] (w : crossingChangeGraph.Walk L L') :
    (hL.tau K - hL'.tau K).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons _ v _ hadj w ih =>
    have hcross : IsCrossingChange _ v := (crossingChangeGraph_adj.mp hadj).2
    have hv : v.IsKnot := hcross.isKnot_iff.mpr hL
    have hstep := hcross.natAbs_tau_sub_le_one hL hv K
    have hrest := ih hv hL'
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- *$`\tau` is $`1`-Lipschitz on the crossing-change graph.* For any two grid knots {lean}`L` and
{lean}`L'`, $`|\tau(L) - \tau(L')|` is bounded by the extended distance
{lean}`crossingChangeGraph.edist L L'`. -/
theorem natAbs_tau_sub_le_edist {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    ((hL.tau K - hL'.tau K).natAbs : ℕ∞) ≤ crossingChangeGraph.edist L L' := by
  rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨w, rfl⟩
  exact Nat.cast_le.mpr (hL.natAbs_tau_sub_le_walk_length hL' K w)

/-- *The unknotting bound $`|\tau(L)| \le u(L)`.* Over any field of characteristic two, the absolute
value of $`\tau(L)` of a grid knot {lean}`L` is at most its unknotting number. -/
theorem natAbs_tau_le_unknottingNumber {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    ((hL.tau K).natAbs : ℕ∞) ≤ L.unknottingNumber := by
  simpa only [unknottingNumber_def, tau_unknot, sub_zero] using
    hL.natAbs_tau_sub_le_edist isKnot_unknot K

end IsKnot

/-- For a grid link {lean}`L` with finite unknotting number,
$`\operatorname{natAbs}(\tau(L)) \le \operatorname{toNat}(u(L))` over any field of characteristic
two. -/
theorem natAbs_tau_le_toNat_unknottingNumber {L : GridLink} (h : L.unknottingNumber ≠ ⊤)
    (K : Type*) [Field K] [CharP K 2] :
    ((isKnot_of_unknottingNumber_ne_top h).tau K).natAbs ≤ L.unknottingNumber.toNat :=
  ENat.natCast_le_natCast.mp <| by
    rw [ENat.natCast_toNat h]
    exact (isKnot_of_unknottingNumber_ne_top h).natAbs_tau_le_unknottingNumber K

/-- For a grid link {lean}`L` with finite unknotting number,
$`|\tau(L)| \le \operatorname{toNat}(u(L))` as integers over any field of characteristic two. -/
theorem abs_tau_le_toNat_unknottingNumber {L : GridLink} (h : L.unknottingNumber ≠ ⊤)
    (K : Type*) [Field K] [CharP K 2] :
    |(isKnot_of_unknottingNumber_ne_top h).tau K| ≤ (L.unknottingNumber.toNat : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact Nat.cast_le.mpr (natAbs_tau_le_toNat_unknottingNumber h K)

end GridLink

/-- *The unknotting bound on a knot grid diagram.* Over any field of characteristic two, the
absolute value of $`\tau(G)` is at most the unknotting number of the grid knot presented by
{lean}`G`. -/
theorem GridDiagram.IsKnot.natAbs_tau_le_unknottingNumber {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] :
    ((hG.tau K).natAbs : ℕ∞) ≤ G.toGridLink.unknottingNumber := by
  simpa only [GridLink.IsKnot.tau_toGridLink] using
    ((GridLink.isKnot_toGridLink G).mpr hG).natAbs_tau_le_unknottingNumber K

end TauCeti
