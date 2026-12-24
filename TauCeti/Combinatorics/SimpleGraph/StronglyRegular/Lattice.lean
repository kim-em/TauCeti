/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.Prod
import TauCeti.Combinatorics.SimpleGraph.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattice graphs are strongly regular

The lattice graph $`K_m \square K_m` is the box product ({name}`SimpleGraph.boxProd`) of two
complete graphs on an $`m`-set $`\alpha`: its vertices are the cells $`(a, b)` of an $`m \times m`
grid, two of them adjacent when they are distinct and lie in a common row or a common column. It is
the rook's graph of an $`m \times m` board, and is isomorphic to the Hamming graph $`H(2, m)`. This
file proves that it is strongly regular with parameters $`(m^2, 2(m - 1), m - 2, 2)`.

A cell has the $`m - 1` other cells of its row and the $`m - 1` other cells of its column as
neighbours. Two cells of one row (or column) have the other $`m - 2` cells of that row (or column)
as common neighbours, and two cells in different rows and columns have the two other corners of
their rectangle.

The parameters use truncated subtraction and hold for every finite $`\alpha`. For $`m = 1` the graph
has one vertex, and $`\mathcal{l} = m - 2` truncates to $`0`.

## Main results

* {forward}`TauCeti.top_boxProd_top_isSRGWith`: $`K_m \square K_m` is strongly regular with
  parameters $`(m^2, 2(m - 1), m - 2, 2)`.

## References

* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012,
  Section 9.1.1 (vi), p. 116.
* A. E. Brouwer and H. Van Maldeghem, _Strongly Regular Graphs_, Cambridge University Press,
  2022, Section 1.1.8, p. 5.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- *Lattice graphs.* The lattice graph $`K_m \square K_m` on an $`m \times m` grid is strongly
regular with parameters $`(m^2, 2(m - 1), m - 2, 2)`, with truncated subtraction. -/
theorem top_boxProd_top_isSRGWith :
    ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)).IsSRGWith (Fintype.card α ^ 2)
      (2 * (Fintype.card α - 1)) (Fintype.card α - 2) 2 where
  card := by rw [Fintype.card_prod, sq]
  regular x := by
    rw [degree_boxProd, IsRegularOfDegree.top x.1, IsRegularOfDegree.top x.2, two_mul]
  of_adj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    rw [card_commonNeighbors_eq_card_filter]
    obtain ⟨hac, rfl⟩ | ⟨hbd, rfl⟩ := by simpa only [boxProd_adj, top_adj] using h
    · have hN : ({u | ((⊤ : SimpleGraph α) □ ⊤).Adj (a, b) u ∧
          ((⊤ : SimpleGraph α) □ ⊤).Adj (c, b) u} : Finset (α × α)) =
          ({a, c}ᶜ : Finset α) ×ˢ {b} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_univ, true_and, boxProd_adj, top_adj, mem_product, mem_compl,
          mem_insert, mem_singleton]
        grind
      rw [hN, card_product, card_compl, card_pair hac, card_singleton, mul_one]
    · have hN : ({u | ((⊤ : SimpleGraph α) □ ⊤).Adj (a, b) u ∧
          ((⊤ : SimpleGraph α) □ ⊤).Adj (a, d) u} : Finset (α × α)) =
          ({a} : Finset α) ×ˢ {b, d}ᶜ := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_univ, true_and, boxProd_adj, top_adj, mem_product, mem_compl,
          mem_insert, mem_singleton]
        grind
      rw [hN, card_product, card_compl, card_pair hbd, card_singleton, one_mul]
  of_not_adj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hne h
    rw [card_commonNeighbors_eq_card_filter]
    have hac : a ≠ c := by rintro rfl; simp_all [boxProd_adj]
    have hbd : b ≠ d := by rintro rfl; simp_all [boxProd_adj]
    have hN : ({u | ((⊤ : SimpleGraph α) □ ⊤).Adj (a, b) u ∧
        ((⊤ : SimpleGraph α) □ ⊤).Adj (c, d) u} : Finset (α × α)) = {(a, d), (c, b)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, boxProd_adj, top_adj, mem_insert, mem_singleton,
        Prod.mk.injEq]
      grind
    rw [hN, card_pair (by simp [hac])]

end TauCeti
