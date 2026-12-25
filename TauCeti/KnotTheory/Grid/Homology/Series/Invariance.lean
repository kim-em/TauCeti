/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Invariance
public import TauCeti.KnotTheory.Grid.Homology.Series.FullyBlocked
import scripts.DocRoles

set_option doc.verso true

/-!
# Grid-move invariance of the bigraded series of simply blocked homology of links

For a grid diagram $`G` of size $`n` presenting an $`\mathcal{l}`-component link and a set $`S`
containing exactly one column of each component, simply blocked grid homology $`\widehat{GH}` is the
partially blocked grid homology of $`S`, with the ($`O`-Maslov, collapsed Alexander) bigrading. This
file proves that when $`\mathcal{l}` is odd its Poincaré series
{name}`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries` is a grid-move
invariant: diagrams related by grid moves have the same series, whatever the blocked columns
({forward (full := TauCeti.OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo)}`OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo`).
Since a finite-dimensional bigraded vector space over $`\mathbb{F}_2` is determined by its Poincaré
series, this says that $`\widehat{GH}` of a link with an odd number of components is invariant as a
bigraded vector space.

The proof cancels factors of $`W` from the invariance of fully blocked grid homology up to
stabilization. If the $`n \times n` diagram $`G` and the $`m \times m` diagram $`G'` are related by
grid moves, the Poincaré series of fully blocked grid homology satisfy
$`P(\widetilde{GH}(G))\, W^m = P(\widetilde{GH}(G'))\, W^n`
({name (full := TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo)}`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo`),
while $`P(\widetilde{GH}(G)) = P(\widehat{GH}(G))\, W^{n - \ell}` in collapsed bidegrees
({name}`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`), and
the two bigradings of $`\widetilde{GH}` differ by a shift depending only on $`\mathcal{l}`, which
grid moves preserve
({name}`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq`). So
$`P(\widehat{GH}(G))\, W^{n - \ell + m} = P(\widehat{GH}(G'))\, W^{m - \ell + n}`, and
multiplication by $`W` is injective. For a knot the invariance of $`\widehat{GH}` is
{name (scope := "TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Invariance")}`TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyIsomorphic_of_movesTo`,
which also supplies the isomorphism.

## Main results

* {forward (full := TauCeti.OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo)}`OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo`:
  for links with an odd number of components, the bigraded Poincaré series of $`\widehat{GH}` is a
  grid-move invariant.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (Proposition 8.2.8,
  $`\widetilde{GH} \cong \widehat{GH} \otimes W^{\otimes (n - \ell)}`, and the invariance of
  $`\widehat{GH}` of a link under grid moves).
-/

public section

namespace TauCeti.OddComponentGridDiagram

open GridDiagram

variable {n m : ℕ}

/-- *Grid-move invariance of the bigraded series of $`\widehat{GH}` of a link with an odd number of
components.* If the grid diagrams {lean}`G` and {lean}`G'` are related by grid moves and {lean}`S`
and {lean}`S'` contain exactly one column of each link component of {lean}`G` and of {lean}`G'`,
then the simply blocked grid homologies blocking {lean}`S` and {lean}`S'` have the same Poincaré
series in ({name}`O`-Maslov, collapsed Alexander) bidegrees. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m} (h : MovesTo G.val G'.val)
    {S : Finset (Fin n)} {S' : Finset (Fin m)}
    (hS : Set.BijOn G.val.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G'.val.componentOfColumn S' Set.univ) :
    G.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.val.exists_mem_sameCycle_of_surjOn hS.surjOn) =
      G'.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G'.val.exists_mem_sameCycle_of_surjOn hS'.surjOn) := by
  have hℓ := h.componentCount_eq
  -- `ℓ ≤ n` and `ℓ ≤ m`, so both sides below carry `n - ℓ + m = m - ℓ + n` factors of `W`.
  have hn := (G.val.card_eq_componentCount_of_bijOn hS).symm.trans_le (Finset.card_le_univ S)
  have hm := (G'.val.card_eq_componentCount_of_bijOn hS').symm.trans_le (Finset.card_le_univ S')
  rw [Fintype.card_fin] at hn hm
  refine mul_left_injective₀
    (pow_ne_zero (n - G.val.componentCount + m) Bigraded.W_ne_zero) ?_
  -- `s` is the shift between the two bigradings of `GH~`, the same for `G` and `G'`.
  set s : Bigraded.Series :=
    AddMonoidAlgebra.single ((0 : ℤ), ((G.val.componentCount : ℤ) - 1) / 2) 1
  have hG := G.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq
  have hG' := G'.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq
  rw [hℓ] at hG'
  calc G.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
          (G.val.exists_mem_sameCycle_of_surjOn hS.surjOn) *
        Bigraded.W ^ (n - G.val.componentCount + m)
      = G.val.collapsedBigradedFullyBlockedHomologyPoincareSeries * Bigraded.W ^ m := by
        rw [G.val.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow hS,
          pow_add, mul_assoc]
    _ = bigradedFullyBlockedHomologyPoincareSeries G * Bigraded.W ^ m * s := by
        rw [hG]
        ring
    _ = bigradedFullyBlockedHomologyPoincareSeries G' * Bigraded.W ^ n * s := by
        rw [bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo h]
    _ = G'.val.collapsedBigradedFullyBlockedHomologyPoincareSeries * Bigraded.W ^ n := by
        rw [hG']
        ring
    _ = G'.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
          (G'.val.exists_mem_sameCycle_of_surjOn hS'.surjOn) *
          Bigraded.W ^ (n - G.val.componentCount + m) := by
        rw [G'.val.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow hS',
          hℓ, mul_assoc, ← pow_add, show m - G.val.componentCount + n =
            n - G.val.componentCount + m by omega]

end TauCeti.OddComponentGridDiagram
