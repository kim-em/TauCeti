/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.PointedMatchedCircle
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.StrandCount
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus algebra

The genus-one pointed matched circle $`Z` has four points, written $`0, 1, 2, 3` here and
$`1, 2, 3, 4` by Lipshitz, Ozsváth and Thurston, matched as $`\{0, 2\}` and $`\{1, 3\}`
({name}`TauCeti.PointedMatchedCircle.genusOne`). Its algebra $`A(Z)` is the matched subalgebra of
the strands algebra $`A(4)` for the matching {name}`TauCeti.PointedMatchedCircle.pair` of $`Z`, and
the summand $`A(Z, 0)` with one strand is the *torus algebra*. By the basis of the one-strand part
of a matched subalgebra ({name}`TauCeti.StrandsAlgebra.oneStrandBasis`), it has the basis consisting
of the idempotents $`\iota_0 = I(\{0\}) + I(\{2\})` and $`\iota_1 = I(\{1\}) + I(\{3\})` of the two
pairs and the single strands of the six chords, $`\rho_1 = (0 \mapsto 1)`,
$`\rho_2 = (1 \mapsto 2)`, $`\rho_3 = (2 \mapsto 3)`, $`\rho_{12} = (0 \mapsto 2)`,
$`\rho_{23} = (1 \mapsto 3)` and $`\rho_{123} = (0 \mapsto 3)`, so it is eight-dimensional
({forward}`TauCeti.StrandsAlgebra.finrank_genusOne`).

Two chords multiply to their concatenation when the first ends where the second starts, and to zero
otherwise: $`\rho_1 \rho_2 = \rho_{12}` but $`\rho_2 \rho_1 = 0`, since $`\rho_2` ends at $`2`,
where $`\rho_1` does not start. A single strand has no crossing, so the differential vanishes on the
torus algebra. These are checked below.

As elements of the summand
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy")}`TauCeti.StrandsAlgebra.matchedSummand`
for the matching {name}`TauCeti.PointedMatchedCircle.pair` of
{name}`TauCeti.PointedMatchedCircle.genusOne` with one strand, the idempotents are
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy")}`TauCeti.StrandsAlgebra.oneStrandIdem`
applied to a pair $`p` and the chords are
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy")}`TauCeti.StrandsAlgebra.oneStrandChord`
applied to the proof $`h` of $`i < j` for a chord $`i \mapsto j`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.2 (the
  genus-one pointed matched circle and its algebra).
-/

public section

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram PointedMatchedCircle

/-- *The torus algebra is eight-dimensional*: the one-strand part of the algebra of the genus-one
pointed matched circle has a basis of two idempotents and six chords. -/
theorem finrank_genusOne (R : Type*) [CommSemiring R] [StrongRankCondition R] :
    Module.finrank R ((matchedSubalgebra R genusOne.pair).toSubmodule ⊓ strandCountPart R 1 :
      Submodule R (StrandsAlgebra R (Fin 4))) = 8 := by
  have hpair : genusOne.pair = ![s(0, 2), s(1, 3), s(0, 2), s(1, 3)] := by
    funext i
    fin_cases i <;> rw [pair_def, genusOne_matching] <;> decide
  have h₁ : Fintype.card (Set.range genusOne.pair) = 2 := by
    rw [← Set.toFinset_card, Set.toFinset_range, hpair]
    decide
  have h₂ : Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 := by
    decide
  rw [finrank_oneStrand, h₁, h₂]

end StrandsAlgebra

end TauCeti

open TauCeti StrandsAlgebra StrandDiagram

/-! ### Products and the differential in the torus algebra -/

/-- `ρ₁ ρ₂ = ρ₁₂`. -/
example :
    (of (single 0 1 (by decide)) * of (single 1 2 (by decide)) :
      StrandsAlgebra (ZMod 2) (Fin 4)) = of (single 0 2 (by decide)) :=
  of_single_mul_of_single _ _

/-- `ρ₂ ρ₁ = 0`: `ρ₂` ends at `2`, where `ρ₁` does not start. -/
example :
    (of (single 1 2 (by decide)) * of (single 0 1 (by decide)) :
      StrandsAlgebra (ZMod 2) (Fin 4)) = 0 :=
  of_single_mul_of_single_of_ne _ _ (by decide)

/-- `ρ₁₂ ρ₃ = ρ₁ ρ₂₃ = ρ₁₂₃`. -/
example :
    (of (single 0 2 (by decide)) * of (single 2 3 (by decide)) :
      StrandsAlgebra (ZMod 2) (Fin 4)) = of (single 0 1 (by decide)) * of (single 1 3 (by decide)) ∧
    (of (single 0 1 (by decide)) * of (single 1 3 (by decide)) :
      StrandsAlgebra (ZMod 2) (Fin 4)) = of (single 0 3 (by decide)) := by
  simp

/-- The differential vanishes on the torus algebra. -/
example (x : StrandsAlgebra (ZMod 2) (Fin 4))
    (hx : x ∈ (matchedSubalgebra (ZMod 2) PointedMatchedCircle.genusOne.pair).toSubmodule ⊓
      strandCountPart (ZMod 2) 1) :
    differential (ZMod 2) (Fin 4) x = 0 :=
  differential_eq_zero_of_mem_strandCountPart le_rfl hx.2
