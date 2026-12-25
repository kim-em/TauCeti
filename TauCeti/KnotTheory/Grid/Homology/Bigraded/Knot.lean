/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Bigraded.NonTorsion
import TauCeti.KnotTheory.Grid.Homology.Bigraded.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov--Alexander bigrading on knot grid homology over $`R[U]`

For a knot grid $`G` and any commutative ring $`R` of characteristic two ({name}`CommRing` $`R` with
{name}`CharP` $`R` $`2`), the $`(O\text{-Maslov}, \text{Alexander})` bigrading of $`GH^-(G)` equips
the $`R[U]`-module {name}`TauCeti.GridDiagram.unblockedHomology` of $`G` over $`R` with an internal
$`\mathbb{Z} \times \mathbb{Z}`-grading over $`R`
({forward (full := TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyGrading)}`GridDiagram.IsKnot.bigradedUnblockedHomologyGrading`).
Under the knot module structure every grid variable acts as $`U`, so multiplication by $`U` lowers
bidegree by $`(2, 1)`
({forward (full := TauCeti.GridDiagram.IsKnot.X_smul_mem_bigradedUnblockedHomologyGrading_piece)}`GridDiagram.IsKnot.X_smul_mem_bigradedUnblockedHomologyGrading_piece`).
Projecting bidegrees onto their second coordinate recovers
{name (full := TauCeti.GridDiagram.IsKnot.alexanderUnblockedHomologyGrading)}`GridDiagram.IsKnot.alexanderUnblockedHomologyGrading`.

On any grid diagram with an odd number of components whose $`X`-marking state receives an even
number of counted rectangles from every grid state, each monomial multiple $`V^e \cdot \lambda^-`
witnesses positive ground-ring {name}`Module.finrank` in bidegree
$`\operatorname{bidegree}(X) - (2 |e|, |e|)` over a commutative ring of characteristic two
({name (full := TauCeti.OddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos)}`OddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos`
in {module}`TauCeti.KnotTheory.Grid.Homology.Bigraded.NonTorsion`), giving a
positive-{name}`Module.finrank` $`U`-tower on knot grids satisfying the same even-rectangle
condition
({forward (full := TauCeti.GridDiagram.IsKnot.finrank_bigradedUnblockedHomologyGrading_piece_pos)}`GridDiagram.IsKnot.finrank_bigradedUnblockedHomologyGrading_piece_pos`).

## References

Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Sections 4.3, 4.6 and Chapters 5
and 6.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (R : Type*)
  [CommRing R] [CharP R 2]

/-- The internal $`(O\text{-Maslov}, \text{Alexander})` bigrading of the $`R[U]`-module $`GH^-` of a
knot grid. -/
noncomputable def bigradedUnblockedHomologyGrading :
    InternalGrading R (G.unblockedHomology R) (ℤ × ℤ) :=
  hG.toOddComponentGridDiagram.bigradedUnblockedHomologyGrading R

/-- The degree-{lean}`g` piece of a knot grid's bigrading is
{name (full := TauCeti.OddComponentGridDiagram.bigradedUnblockedHomologyPiece)}`bigradedUnblockedHomologyPiece`.
-/
@[simp]
theorem bigradedUnblockedHomologyGrading_piece (g : ℤ × ℤ) :
    (hG.bigradedUnblockedHomologyGrading R).piece g =
      hG.toOddComponentGridDiagram.bigradedUnblockedHomologyPiece R g := by
  rw [bigradedUnblockedHomologyGrading,
    OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece]

/-- Over any commutative ring of characteristic two, each homogeneous piece of a knot
grid's bundled bigrading on $`GH^-` is finitely generated over the ground ring. -/
instance finite_bigradedUnblockedHomologyGrading_piece (g : ℤ × ℤ) :
    Module.Finite R ((hG.bigradedUnblockedHomologyGrading R).piece g) := by
  rw [bigradedUnblockedHomologyGrading_piece]
  exact hG.toOddComponentGridDiagram.finite_bigradedUnblockedHomologyPiece R g

/-- Coarsening a knot grid's $`(O\text{-Maslov}, \text{Alexander})` bigrading along {name}`Prod.snd`
recovers its Alexander grading. -/
@[simp]
theorem coarsen_bigradedUnblockedHomologyGrading_snd :
    (hG.bigradedUnblockedHomologyGrading R).coarsen Prod.snd =
      hG.alexanderUnblockedHomologyGrading R := by
  refine InternalGrading.ext fun a ↦ Submodule.ext fun y ↦ ?_
  rw [bigradedUnblockedHomologyGrading,
    hG.toOddComponentGridDiagram.coarsen_bigradedUnblockedHomologyGrading_snd,
    mem_alexanderUnblockedHomologyGrading_piece_iff,
    OddComponentGridDiagram.mem_alexanderUnblockedHomologyGrading_piece_iff]

/-- Multiplication by $`U` lowers the $`(O\text{-Maslov}, \text{Alexander})` bidegree of knot grid
homology by $`(2, 1)`. -/
theorem X_smul_mem_bigradedUnblockedHomologyGrading_piece {g : ℤ × ℤ}
    {y : G.unblockedHomology R}
    (hy : y ∈ (hG.bigradedUnblockedHomologyGrading R).piece g) :
    letI := hG.unblockedHomologyModule R
    (Polynomial.X : Polynomial R) • y ∈
      (hG.bigradedUnblockedHomologyGrading R).piece (g - (2, 1)) := by
  let _ := hG.unblockedHomologyModule R
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩
  rw [bigradedUnblockedHomologyGrading_piece] at hy ⊢
  rw [hG.X_smul_unblockedHomology i y]
  exact hG.toOddComponentGridDiagram.X_smul_mem_bigradedUnblockedHomologyPiece R i hy

/-- Multiplication by $`U^k` lowers the $`(O\text{-Maslov}, \text{Alexander})` bidegree of knot grid
homology by $`(2 \cdot k, k)`. -/
theorem X_pow_smul_mem_bigradedUnblockedHomologyGrading_piece (k : ℕ) {g : ℤ × ℤ}
    {y : G.unblockedHomology R}
    (hy : y ∈ (hG.bigradedUnblockedHomologyGrading R).piece g) :
    letI := hG.unblockedHomologyModule R
    (Polynomial.X ^ k : Polynomial R) • y ∈
      (hG.bigradedUnblockedHomologyGrading R).piece (g - (2 * (k : ℤ), (k : ℤ))) := by
  let _ := hG.unblockedHomologyModule R
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩
  rw [bigradedUnblockedHomologyGrading_piece] at hy ⊢
  have h := hG.toOddComponentGridDiagram.monomial_smul_mem_bigradedUnblockedHomologyPiece R
    (Finsupp.single i k) (1 : R) hy
  rwa [← X_pow_eq_monomial, ← hG.aeval_smul_unblockedHomology (R := R) (MvPolynomial.X i ^ k) y,
    map_pow, aeval_X, Finsupp.degree_single] at h

/-- Multiplication by a monomial $`r \cdot U^k` lowers the $`(O\text{-Maslov}, \text{Alexander})`
bidegree of knot grid homology by $`(2 \cdot k, k)`. -/
theorem monomial_smul_mem_bigradedUnblockedHomologyGrading_piece (k : ℕ) (r : R) {g : ℤ × ℤ}
    {y : G.unblockedHomology R}
    (hy : y ∈ (hG.bigradedUnblockedHomologyGrading R).piece g) :
    letI := hG.unblockedHomologyModule R
    (Polynomial.monomial k r : Polynomial R) • y ∈
      (hG.bigradedUnblockedHomologyGrading R).piece (g - (2 * (k : ℤ), (k : ℤ))) := by
  let _ := hG.unblockedHomologyModule R
  have := hG.isScalarTower_unblockedHomology (R := R)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, Polynomial.C_eq_algebraMap,
    algebraMap_smul]
  exact Submodule.smul_mem _ r (hG.X_pow_smul_mem_bigradedUnblockedHomologyGrading_piece R k hy)

/-- On a knot grid, the class of the {name}`X`-marking state is homogeneous of bidegree
$`(M_O(X), A(X))`. -/
theorem XMarkingClass_mem_bigradedUnblockedHomologyGrading_piece :
    G.XMarkingClass R ∈
      (hG.bigradedUnblockedHomologyGrading R).piece
        (hG.toOddComponentGridDiagram.bidegree G.X) := by
  rw [bigradedUnblockedHomologyGrading_piece]
  exact hG.toOddComponentGridDiagram.XMarkingClass_mem_bigradedUnblockedHomologyPiece R

/-- On a knot grid whose {name}`X`-marking state receives an even number of counted rectangles from
every grid state, each $`U^k \cdot \lambda^-` witnesses positive {name}`Module.finrank` in bidegree
$`\operatorname{bidegree}(X) - (2k, k)` over any commutative ring of characteristic two. -/
theorem finrank_bigradedUnblockedHomologyGrading_piece_pos
    (hX : ∀ x : GridState n, Even (G.unblockedRectangles x G.X).card) (k : ℕ) :
    0 < Module.finrank R ((hG.bigradedUnblockedHomologyGrading R).piece
      (hG.toOddComponentGridDiagram.bidegree G.X - (2 * (k : ℤ), (k : ℤ)))) := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩
  rw [bigradedUnblockedHomologyGrading_piece]
  have h := hG.toOddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos R hX
    (Finsupp.single i k)
  rwa [Finsupp.degree_single] at h

end GridDiagram.IsKnot

end TauCeti
