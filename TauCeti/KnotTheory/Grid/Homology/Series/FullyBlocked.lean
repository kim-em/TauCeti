/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.InternalGrading
public import TauCeti.Algebra.Bigraded.Stabilization
public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Bigraded
public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked
import TauCeti.LinearAlgebra.Dimension.DirectSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The bigraded series of fully blocked grid homology

For a grid diagram $`G` of size $`n` presenting an $`\mathcal{l}`-component link, fully blocked grid
homology $`\widetilde{GH}` is simply blocked grid homology $`\widehat{GH}` tensored with
$`n - \mathcal{l}` copies of the two-dimensional bigraded space $`W`, which has one generator in
bidegree $`(0, 0)` and one in bidegree $`(-1, -1)`. At the level of Poincaré series this reads

$`P(\widetilde{GH}(G)) = P(\widehat{GH}(G)) \cdot W^{n - \mathcal{l}}`

({forward}`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`),
with both series in the ($`O`-Maslov, collapsed Alexander) bidegrees over $`\mathbb{F}_2`, for any
number of components. It refines the dimension count
$`\dim \widetilde{GH} = 2^{n - \mathcal{l}} \dim \widehat{GH}`
({name}`TauCeti.GridDiagram.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul`) to each
bidegree. In particular the two series have the same class modulo $`W`-stabilization
({name}`TauCeti.Bigraded.stableMk_mul_W_pow`).

* *Partially blocked series.* The partially blocked homology
  {forward_lean}`TauCeti.GridDiagram.partiallyBlockedHomology S` of a set $`S` of columns meeting
  every link component is finite-dimensional, so its collapsed bigrading has a finite Poincaré
  series ({forward}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries`, an
  instance of {name}`TauCeti.InternalGrading.poincareSeries`). When $`S` has exactly one column on
  each component this is the series of $`\widehat{GH}` of the link, and it does not depend on the
  choice of $`S`
  ({forward}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn`).
* *Blocking more columns.* Blocking one more column $`t` on the component of a blocked column splits
  the homology along a homotopy of bidegree $`(-1, -1)`, so the bidegree-$`g` piece after blocking
  $`t` has the rank of the bidegree-$`g` piece plus that of the bidegree-$`(g + (1, 1))` piece
  before
  ({name}`TauCeti.GridDiagram.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert`).
  This is the coefficient formula $`(P \cdot W)(g) = P(g) + P(g + (1, 1))` of
  {name}`TauCeti.Bigraded.W`, so blocking the columns of $`T \supseteq S` multiplies the series by
  $`W^{|T| - |S|}`
  ({forward}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow`).
* *Fully blocked homology.* Blocking every column gives $`\widetilde{GH}`
  ({name}`TauCeti.GridDiagram.partiallyBlockedHomologyUnivEquiv`), graded by transport along that
  identification ({name}`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyGrading`). For an
  odd number of components this is the ($`O`-Maslov, Alexander) bigrading of $`\widetilde{GH}` with
  the Alexander degree shifted by $`(\mathcal{l} - 1) / 2`
  ({name}`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq`),
  so its collapsed series is the ($`O`-Maslov, Alexander) series of $`\widetilde{GH}` shifted by
  $`(0, (\mathcal{l} - 1) / 2)`
  ({forward}`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq`).
  For a knot the two bigradings agree, and the formula specializes to
  $`P(\widetilde{GH}(G)) = P(\widehat{GH}(G)) \cdot W^{n - 1}` in the ($`O`-Maslov, Alexander)
  bidegrees
  ({forward}`TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`).

## Main definitions

* {forward}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries`: the
  Poincaré series of partially blocked homology, for columns meeting every link component.
* {forward}`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries`: the Poincaré
  series of $`\widetilde{GH}` in the collapsed bigrading.

## Main results

* {forward}`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`:
  the Poincaré series of $`\widetilde{GH}` of a grid of size $`n` presenting an
  $`\mathcal{l}`-component link is that of $`\widehat{GH}` times $`W^{n - \mathcal{l}}`.
* {forward}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn`:
  the Poincaré series of $`\widehat{GH}` of a link does not depend on the blocked markings.
* {forward}`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq`:
  for an odd number of components, comparison with the ($`O`-Maslov, Alexander) series of
  $`\widetilde{GH}`.
* {forward}`TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`: the
  case of a knot, in the ($`O`-Maslov, Alexander) bidegrees.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 4.6 (Proposition 4.6.15:
  $`\widetilde{GH} \cong \widehat{GH} \otimes W^{n - 1}` as bigraded vector spaces for knots) and
  Section 8.2 (Proposition 8.2.8: $`\widetilde{GH} \cong \widehat{GH} \otimes W^{n - \mathcal{l}}`
  for an $`\mathcal{l}`-component link).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, _On combinatorial link Floer homology_,
  Geom. Topol. 11 (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), Section 2.
-/

public section

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

local notation "F" => ZMod 2

/-! ### The series of partially blocked homology -/

section PartiallyBlocked

variable {S : Finset (Fin n)} (hS : ∀ t, ∃ i ∈ S, G.componentPerm.SameCycle t i)
include hS

/-- The ({name}`O`-Maslov, collapsed Alexander) Poincaré series of the partially blocked grid
homology of a set {lean}`S` of columns meeting every link component: its coefficient in bidegree
$`g` is the dimension of the bidegree-$`g` piece. When {lean}`S` has exactly one column on each
component, this is the series of simply blocked grid homology $`\widehat{GH}` of the link. -/
noncomputable def collapsedBigradedPartiallyBlockedHomologyPoincareSeries : Bigraded.Series :=
  have := G.finite_partiallyBlockedHomology hS
  (G.collapsedBigradedPartiallyBlockedHomologyGrading S).poincareSeries

/-- The coefficient of the partially blocked series in bidegree {lean}`g` is the dimension of the
collapsed bidegree-{lean}`g` piece. -/
@[simp]
theorem coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries (g : ℤ × ℤ) :
    (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS).coeff g =
      Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g) :=
  have := G.finite_partiallyBlockedHomology hS
  InternalGrading.coeff_poincareSeries _ g

/-- The total dimension of the partially blocked series is the dimension of the partially blocked
homology. -/
@[simp]
theorem totalDim_collapsedBigradedPartiallyBlockedHomologyPoincareSeries :
    Bigraded.totalDim (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS) =
      Module.finrank F (G.partiallyBlockedHomology S) :=
  have := G.finite_partiallyBlockedHomology hS
  InternalGrading.totalDim_poincareSeries _

/-- Blocking the columns of {lean}`U` in addition to columns {lean}`S` meeting every link component
multiplies the partially blocked series by $`W^{|U|}`, bidegree by bidegree. -/
private theorem rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union
    {U : Finset (Fin n)} (hSU : Disjoint S U) (g : ℤ × ℤ) :
    Module.rank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading (S ∪ U)).piece g) =
      (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS * Bigraded.W ^ U.card).coeff
        g := by
  induction U using Finset.induction_on generalizing g with
  | empty =>
    have := G.finite_partiallyBlockedHomology hS
    rw [Finset.union_empty, Finset.card_empty, pow_zero, mul_one,
      coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries, Module.finrank_eq_rank]
  | insert t U htU ih =>
    obtain ⟨i, hi, hti⟩ := hS t
    have htS : t ∉ S := Finset.disjoint_right.mp hSU (Finset.mem_insert_self t U)
    have hSU' : Disjoint S U := hSU.mono_right (Finset.subset_insert t U)
    rw [Finset.union_insert, G.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert
      hti (Finset.mem_union_left U hi) (by simp [htS, htU]), ih hSU' g, ih hSU' (g + (1, 1)),
      Finset.card_insert_of_notMem htU, pow_succ, ← mul_assoc, Bigraded.coeff_mul_W, Nat.cast_add]

/-- *Blocking more columns multiplies the series by a power of $`W`.* If the columns {lean}`S` meet
every link component and $`S \subseteq T`, the ({name}`O`-Maslov, collapsed Alexander) Poincaré
series of the partially blocked homology of {lean}`T` is that of {lean}`S` times $`W^{|T| - |S|}`.
-/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow {T : Finset (Fin n)}
    (hST : S ⊆ T) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (fun t => (hS t).imp fun _ h => ⟨hST h.1, h.2⟩) =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS *
        Bigraded.W ^ (T.card - S.card) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have h := G.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union hS (U := T \ S)
    Finset.disjoint_sdiff g
  have := G.finite_partiallyBlockedHomology fun t => (hS t).imp fun _ h => ⟨hST h.1, h.2⟩
  rw [Finset.union_sdiff_of_subset hST, Finset.card_sdiff_of_subset hST,
    ← Module.finrank_eq_rank] at h
  rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]
  exact_mod_cast h

end PartiallyBlocked

/-- *The series of $`\widehat{GH}` of a link does not depend on the blocked markings.* Any two sets
{lean}`S` and {lean}`S'` containing exactly one column of each link component have the same
partially blocked series. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.exists_mem_sameCycle_of_surjOn hS.surjOn) =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.exists_mem_sameCycle_of_surjOn hS'.surjOn) :=
  have := G.finite_partiallyBlockedHomology_of_surjOn hS.surjOn
  have := G.finite_partiallyBlockedHomology_of_surjOn hS'.surjOn
  InternalGrading.poincareSeries_eq_of_finrank_piece_eq
    (G.finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq_of_bijOn hS hS')

/-! ### The collapsed series of fully blocked homology -/

/-- The finite ({name}`O`-Maslov, collapsed Alexander) Poincaré series of fully blocked grid
homology $`\widetilde{GH}`: its coefficient in bidegree $`g` is the dimension of the bidegree-$`g`
piece. -/
noncomputable def collapsedBigradedFullyBlockedHomologyPoincareSeries : Bigraded.Series :=
  G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries (S := Finset.univ)
    fun t => ⟨t, Finset.mem_univ t, Equiv.Perm.SameCycle.refl _ t⟩

/-- The coefficient of the series of $`\widetilde{GH}` in bidegree {lean}`g` is the dimension of the
collapsed bidegree-{lean}`g` piece. -/
@[simp]
theorem coeff_collapsedBigradedFullyBlockedHomologyPoincareSeries (g : ℤ × ℤ) :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries.coeff g =
      Module.finrank F (G.collapsedBigradedFullyBlockedHomologyGrading.piece g) := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
    collapsedBigradedFullyBlockedHomologyGrading_piece, LinearEquiv.finrank_map_eq]

/-- The total dimension of the series of $`\widetilde{GH}` is the dimension of $`\widetilde{GH}`. -/
@[simp]
theorem totalDim_collapsedBigradedFullyBlockedHomologyPoincareSeries :
    Bigraded.totalDim G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      Module.finrank F G.fullyBlockedHomology := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    totalDim_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
    G.partiallyBlockedHomologyUnivEquiv.finrank_eq]

/-- *Fully blocked grid homology is $`\widehat{GH} \otimes W^{n - \mathcal{l}}`, bigraded.* For a
grid diagram of size {lean}`n` presenting an $`\mathcal{l}`-component link and a set {lean}`S`
containing exactly one column of each component, the ({name}`O`-Maslov, collapsed Alexander)
Poincaré series of fully blocked grid homology $`\widetilde{GH}` is that of simply blocked grid
homology $`\widehat{GH}`, the partially blocked homology of {lean}`S`, times $`W^{n - \mathcal{l}}`,
where $`W` has one generator in bidegree $`(0, 0)` and one in bidegree $`(-1, -1)`. -/
theorem collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow {S : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ) :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
          (G.exists_mem_sameCycle_of_surjOn hS.surjOn) *
        Bigraded.W ^ (n - G.componentCount) := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow
      (G.exists_mem_sameCycle_of_surjOn hS.surjOn) (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, G.card_eq_componentCount_of_bijOn hS]

end TauCeti.GridDiagram

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- *Comparison with the series of $`\widetilde{GH}`.* For a grid diagram with an odd number
$`\mathcal{l}` of components, the collapsed-bidegree Poincaré series of fully blocked grid homology
$`\widetilde{GH}` is its ($`O`-Maslov, Alexander) Poincaré series shifted by
$`(0, (\mathcal{l} - 1) / 2)`. -/
theorem collapsedBigradedFullyBlockedHomologyPoincareSeries_eq :
    G.val.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries *
        AddMonoidAlgebra.single (0, ((G.val.componentCount : ℤ) - 1) / 2) 1 := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  obtain ⟨h, rfl⟩ : ∃ h, h + (0, ((G.val.componentCount : ℤ) - 1) / 2) = g :=
    ⟨g - (0, ((G.val.componentCount : ℤ) - 1) / 2), sub_add_cancel _ _⟩
  rw [GridDiagram.coeff_collapsedBigradedFullyBlockedHomologyPoincareSeries,
    collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq,
    bigradedFullyBlockedHomologyGrading_piece, AddMonoidAlgebra.coeff_mul_single_add,
    coeff_bigradedFullyBlockedHomologyPoincareSeries, mul_one]

end TauCeti.OddComponentGridDiagram

namespace TauCeti.GridDiagram.IsKnot

open OddComponentGridDiagram

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

local notation "F" => ZMod 2

/-- For a knot, the collapsed series of fully blocked homology is its ($`O`-Maslov, Alexander)
series. -/
theorem collapsedBigradedFullyBlockedHomologyPoincareSeries_eq :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [coeff_collapsedBigradedFullyBlockedHomologyPoincareSeries,
      coeff_bigradedFullyBlockedHomologyPoincareSeries,
      hG.collapsedBigradedFullyBlockedHomologyGrading_piece_eq,
      bigradedFullyBlockedHomologyGrading_piece])

/-- For a knot, the collapsed series of the partially blocked homology of one column {lean}`i` is
the ($`O`-Maslov, Alexander) series of simply blocked homology $`\widehat{GH}`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton_eq (i : Fin n) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries (S := {i})
        (fun t => ⟨i, Finset.mem_singleton_self i, hG.sameCycle_componentPerm t i⟩) =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
      coeff_bigradedSimplyBlockedHomologyPoincareSeries,
      hG.collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq,
      ((hG.isHomogeneous_partiallyBlockedHomologySingletonEquiv i).pieceEquiv g).finrank_eq,
      bigradedHatHomologyGrading_piece])

/-- *Fully blocked grid homology is $`\widehat{GH} \otimes W^{n - 1}`, bigraded.* For a knot grid of
size {lean}`n` and any blocked column {lean}`i`, the ($`O`-Maslov, Alexander) Poincaré series of
fully blocked grid homology $`\widetilde{GH}` is that of simply blocked grid homology
$`\widehat{GH}` times $`W^{n - 1}`, where $`W` has one generator in bidegree $`(0, 0)` and one in
bidegree $`(-1, -1)`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow (i : Fin n) :
    hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i * Bigraded.W ^ (n - 1) := by
  rw [← hG.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq,
    ← hG.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton_eq i,
    collapsedBigradedFullyBlockedHomologyPoincareSeries,
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow _
      (Finset.subset_univ {i}),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

end TauCeti.GridDiagram.IsKnot
