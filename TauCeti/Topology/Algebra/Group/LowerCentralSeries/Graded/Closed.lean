/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Closed
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.PadicModule
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded bracket of the closed lower central series

The successive quotients of the closed lower central series are the case $`p = 0` of Tau Ceti's
graded pieces for the lower $`p`-series. This file gives that specialization its consumer-facing
names; its commutator formula is
{forward (full := TauCeti.lcsBracket_lcsGradedMk)}`lcsBracket_lcsGradedMk`. The
$`\mathbb{Z}_p`-module structure and bilinearity results for a pro-$`p` group are the case $`q = 0`
of the results in {module}`TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.PadicModule`.

## Main definitions

* {forward}`TauCeti.lcsGradedPiece`: the successive quotient $`\gamma_n(G) / \gamma_{n+1}(G)`,
  written additively.
* {forward}`TauCeti.lcsGradedMk`: the class of an element of $`\gamma_n(G)`.
* {forward}`TauCeti.lcsBracket`: the bracket induced by the group commutator.

## Main results

* {forward}`TauCeti.lcsGradedMk_conj`: conjugation is trivial on each graded piece.
* {forward}`TauCeti.lcsGradedMk_surjective`: every graded class has a closed-series representative.
* {forward}`TauCeti.lcsBracket_lcsGradedMk`: the bracket of two classes is the class of the
  commutator.

## References

* M. Lazard, _Sur les groupes nilpotents et les anneaux de Lie_, Ann. Sci. École Norm. Sup. 71
  (1954).
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The {lean}`n`-th graded piece of the closed lower central series, written additively. It is a
profinite abelian group when {lean}`G` is profinite. -/
abbrev lcsGradedPiece (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : Type u :=
  gradedPiece 0 G n

/-- The class in $`\gamma_n(G) / \gamma_{n+1}(G)` of an element of $`\gamma_n(G)`. -/
abbrev lcsGradedMk (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) (x : closedLowerCentralSeries G n) : lcsGradedPiece G n :=
  gradedMk 0 G n ⟨x, by rw [← closedLowerCentralSeries_def]; exact x.property⟩

/-- Every class in a closed lower-central-series graded piece has a representative in that
term of the closed lower central series. -/
theorem lcsGradedMk_surjective (n : ℕ) : Function.Surjective (lcsGradedMk G n) := fun x ↦ by
  obtain ⟨y, rfl⟩ := gradedMk_surjective n x
  have hy : (y : G) ∈ closedLowerCentralSeries G n := by
    rw [closedLowerCentralSeries_def]
    exact y.property
  exact ⟨⟨y, hy⟩, rfl⟩

/-- Conjugation acts trivially on every graded piece of the closed lower central series. -/
@[simp]
theorem lcsGradedMk_conj (n : ℕ) (g : G) (x : closedLowerCentralSeries G n) :
    lcsGradedMk G n
        ⟨g * x * g⁻¹, (closedLowerCentralSeries_normal (G := G) n).conj_mem x x.property g⟩ =
      lcsGradedMk G n x := by
  rw [gradedMk_eq_gradedMk_iff]
  exact mk_conj_of_mem_pLowerCentralSeries
    (closedLowerCentralSeries_def G n ▸ x.property) g

/-- The bracket on the graded pieces of the closed lower central series. Its degree is
$`j + k + 1` because the series is indexed from zero. -/
abbrev lcsBracket (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (j k : ℕ) :
    lcsGradedPiece G j →+ lcsGradedPiece G k →+ lcsGradedPiece G (j + k + 1) :=
  gradedBracket 0 G j k

/-- The closed-series bracket on classes is represented by the group commutator. -/
theorem lcsBracket_lcsGradedMk {j k : ℕ} (x : closedLowerCentralSeries G j)
    (y : closedLowerCentralSeries G k) :
    lcsBracket G j k (lcsGradedMk G j x) (lcsGradedMk G k y) =
      lcsGradedMk G (j + k + 1)
        ⟨⁅(x : G), (y : G)⁆,
          (commutator_closedLowerCentralSeries_le j k)
            (Subgroup.commutator_mem_commutator x.property y.property)⟩ := by
  rw [lcsBracket, lcsGradedMk, lcsGradedMk, gradedBracket_gradedMk]

end TauCeti
