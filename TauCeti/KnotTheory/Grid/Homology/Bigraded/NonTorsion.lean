/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic
public import TauCeti.KnotTheory.Grid.Homology.NonTorsion
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.KnotTheory.Grid.Homology.Bigraded.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Bigraded homogeneity and positive {name}`Module.finrank` of the $`X`-marking class

For a grid diagram $`G` with an odd number of link components and any commutative ring $`R` of
characteristic two ({name}`CommRing` $`R` and {name}`CharP` $`R` $`2`), the class
{lean}`fun (n : ℕ) (G : TauCeti.OddComponentGridDiagram n) (R : Type) [CommRing R] [CharP R 2] => G.val.XMarkingClass R`
of the $`X`-marking state in $`GH^-(G)` lies in the Maslov--Alexander bidegree $`(M_O(X), A(X))`,
where $`X` is the $`X`-marking state of $`G`
({forward (full := TauCeti.OddComponentGridDiagram.XMarkingClass_mem_bigradedUnblockedHomologyPiece)}`OddComponentGridDiagram.XMarkingClass_mem_bigradedUnblockedHomologyPiece`).

When every grid state has an even number of counted rectangles into the $`X`-marking state of $`G`,
each monomial multiple $`V^e \cdot \lambda^-` generates an injective ground-ring line inside the
piece of bidegree $`\operatorname{bidegree}(X) - (2|e|, |e|)`, giving positive ground-ring
{name}`Module.finrank` along the entire monomial cone
({forward (full := TauCeti.OddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos)}`OddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos`).

## Main results

* {forward}`TauCeti.OddComponentGridDiagram.XMarkingClass_mem_bigradedUnblockedHomologyPiece`: the
  $`X`-marking class lies in
  {lean}`fun (n : ℕ) (G : TauCeti.OddComponentGridDiagram n) (R : Type) [CommRing R] [CharP R 2] => G.bigradedUnblockedHomologyPiece R (G.bidegree G.val.X)`.
* {forward}`TauCeti.OddComponentGridDiagram.finrank_bigradedUnblockedHomologyPiece_pos`: under the
  even-rectangle parity hypothesis at the $`X`-marking state of $`G`, every monomial multiple
  $`V^e \cdot \lambda^-` witnesses positive ground-ring {name}`Module.finrank` in bidegree
  $`\operatorname{bidegree}(X) - (2|e|, |e|)`.

## References

Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Sections 4.3, 4.6, and Chapter 6.
-/

public section

open MvPolynomial

namespace TauCeti.OddComponentGridDiagram

/-- On a grid diagram with an odd number of link components, the class of the {name}`X`-marking
state is homogeneous of bidegree $`(M_O(X), A(X))`, where $`X` is the $`X`-marking state of $`G`. -/
theorem XMarkingClass_mem_bigradedUnblockedHomologyPiece {n : ℕ}
    (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2] :
    G.val.XMarkingClass R ∈ G.bigradedUnblockedHomologyPiece R (G.bidegree G.val.X) := by
  rw [G.val.XMarkingClass_def]
  refine G.unblockedHomologyClass_mem_bigradedUnblockedHomologyPiece R ?_
  rw [G.val.coe_XMarkingCycle]
  exact G.single_one_mem_bigradedChainMinusPiece R G.val.X

/-- On an odd-component grid diagram whose {name}`X`-marking state receives an even number of
counted rectangles from every grid state, every monomial multiple $`V^e \cdot \lambda^-` witnesses
positive {name}`Module.finrank` in bidegree $`\operatorname{bidegree}(X) - (2|e|, |e|)` over any
commutative ring of characteristic two.
-/
theorem finrank_bigradedUnblockedHomologyPiece_pos {n : ℕ} (G : OddComponentGridDiagram n)
    (K : Type*) [CommRing K] [CharP K 2]
    (hX : ∀ x : GridState n, Even (G.val.unblockedRectangles x G.val.X).card) (e : Fin n →₀ ℕ) :
    0 < Module.finrank K
      (G.bigradedUnblockedHomologyPiece K
        (G.bidegree G.val.X - (2 * (e.degree : ℤ), (e.degree : ℤ)))) := by
  have : Nontrivial K := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  have hmem : (monomial e (1 : K)) • G.val.XMarkingClass K ∈
      G.bigradedUnblockedHomologyPiece K
        (G.bidegree G.val.X - (2 * (e.degree : ℤ), (e.degree : ℤ))) :=
    G.monomial_smul_mem_bigradedUnblockedHomologyPiece K e 1
      (G.XMarkingClass_mem_bigradedUnblockedHomologyPiece K)
  have hinj := G.val.injective_toSpanSingleton_monomial_smul_XMarkingClass K hX e hmem
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hle
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle

end TauCeti.OddComponentGridDiagram
