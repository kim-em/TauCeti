/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Stabilization.Grading
public import TauCeti.KnotTheory.Grid.Stabilization.Map.Basic
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain map of an $`X`-stabilization preserves the bigrading

Let $`G` be a grid diagram of size $`n` with an odd number of link components, let $`s` be a column,
and let $`G'` =
{lean}`fun {n : ℕ} (G : TauCeti.GridDiagram n) (s : Fin n) => G.stabilizeX s.castSucc (G.X s).castSucc s`
applied to $`G` and $`s` be the stabilization splitting the $`X`-marking of column $`s`. Adding the
center of the new block to a state of $`G` lowers its doubled Alexander grading by two
({name (full := TauCeti.GridDiagram.alexanderTwoℤ_stabilizeX_insertPoint)}`GridDiagram.alexanderTwoℤ_stabilizeX_insertPoint`),
so the parity criterion
{name (full := TauCeti.GridDiagram.even_alexanderTwoℤ_iff)}`GridDiagram.even_alexanderTwoℤ_iff`
shows that $`G'` again has an odd number of components
({name (full := TauCeti.OddComponentGridDiagram.stabilizeX)}`OddComponentGridDiagram.stabilizeX`, in
{module}`TauCeti.KnotTheory.Grid.Stabilization.Grading`). Both unblocked complexes
$`\mathit{GC}^-(G')` and $`\mathit{GC}^-(G)` therefore carry the ($`O`-Maslov, Alexander) bigrading
of {module}`TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain`.

This file proves that the coefficient formula for the stabilization comparison has bidegree
$`(0, 0)` over every commutative ring. On a chain $`c` it is $`H_I^N` applied to the off-center part
of $`c`, followed by the renaming $`V_j \mapsto V_{\operatorname{predAbove}_s(j)}` that merges the
two variables of the new block. A monomial $`V^e \cdot y` of $`c`, for $`y` an off-center state,
therefore contributes terms $`V^{e + O(r)} \cdot x` with the exponent renamed, one for each
rectangle $`r` of the $`X_2`-homotopy from $`y` to the state $`x'` obtained by inserting the center
of the new block into $`x`. Renaming variables does not change the total degree, and each such term
has the bigrading of $`V^e \cdot y`
({name (full := TauCeti.GridDiagram.maslovOℤ_stabilizeX_eq_of_isEmpty)}`GridDiagram.maslovOℤ_stabilizeX_eq_of_isEmpty`
and
{name (full := TauCeti.GridDiagram.alexander_stabilizeX_eq_of_mem_XHomotopyRectangles)}`GridDiagram.alexander_stabilizeX_eq_of_mem_XHomotopyRectangles`).

This formula is the underlying function of
{name (scope := "TauCeti.KnotTheory.Grid.Stabilization.Homology")}`TauCeti.GridDiagram.stabilizeXChainMap`
({name (scope := "TauCeti.KnotTheory.Grid.Stabilization.Homology")}`TauCeti.GridDiagram.stabilizeXChainMap_apply`).
Over a commutative ring of characteristic two, it is also the component of
{name (full := TauCeti.GridDiagram.stabilizeXMap)}`GridDiagram.stabilizeXMap`
({name (full := TauCeti.GridDiagram.stabilizeXMap_f_apply)}`GridDiagram.stabilizeXMap_f_apply`), so
that chain map has bidegree $`(0, 0)`.

Since {forward_lean (ns := TauCeti.GridDiagram)}`stabilizeXMap` is a quasi-isomorphism
({name (full := TauCeti.GridDiagram.quasiIso_stabilizeXMap)}`GridDiagram.quasiIso_stabilizeXMap`),
this is the chain-level input for identifying the bigraded homologies $`\mathit{GH}^-(G')` and
$`\mathit{GH}^-(G)`, and so the invariants $`\tau` of a knot grid and of this stabilization.

The same holds, for any number of link components, for the ($`O`-Maslov, collapsed Alexander)
bigrading
({name (full := TauCeti.GridDiagram.collapsedAlexander_stabilizeX_eq_of_mem_XHomotopyRectangles)}`GridDiagram.collapsedAlexander_stabilizeX_eq_of_mem_XHomotopyRectangles`).

## Main results

* {forward}`TauCeti.OddComponentGridDiagram.stabilizeXCoefficientFormula_mem_bigradedChainMinusPiece`:
  the stabilization coefficient formula preserves the bigrading of $`\mathit{GC}^-` over every
  commutative ring.
* {forward}`TauCeti.GridDiagram.stabilizeXCoefficientFormula_mem_collapsedBigradedChainMinusPiece`:
  it preserves the collapsed bigrading of $`\mathit{GC}^-` of a diagram with any number of
  components.

## References

This is the statement that the stabilization quasi-isomorphism is bigraded, in the proof of
stabilization invariance in Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_,
Section 5.2, and Manolescu--Ozsváth--Szabó--Thurston, _On combinatorial link Floer homology_,
Section 3.2.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (s : Fin n) (R : Type*) [CommRing R]

/-- Every monomial $`V^e \cdot x` of the image of a chain {lean}`c` under the stabilization map has
the collapsed bidegree of some monomial $`V^d \cdot y` of {lean}`c`. -/
private theorem exists_collapsedMonomialBidegree_eq_of_mem_support
    {c : GridChainMinus R (n + 1)} {x : GridState n} {e : Fin n →₀ ℕ}
    (he : e ∈ (Finsupp.mapRange (rename s.predAbove) (map_zero _)
      (G.stabilizeXOffCenterToCenter s R (G.stabilizeXOffCenterProjection s R c)) x).support) :
    ∃ y : GridState (n + 1), ∃ d ∈ (c y).support,
      G.collapsedMonomialBidegree x e =
        (G.stabilizeX s.castSucc (G.X s).castSucc s).collapsedMonomialBidegree y d := by
  classical
  rw [Finsupp.mapRange_apply] at he
  -- The monomial `e` is the renaming of a monomial `u` of the coefficient before renaming.
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp he)
  replace hu := MvPolynomial.mem_support_iff.mpr hu
  -- The monomial `u` comes from a monomial `d` of `c` at an off-center state `y` and a rectangle
  -- `r` of the `X₂`-homotopy from `y` to the center state of `x`.
  rw [stabilizeXOffCenterToCenter_apply, Finsupp.sum] at hu
  obtain ⟨y, -, huy⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
  obtain ⟨d, hd, d', hd', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ huy)
  obtain ⟨r, hr, rfl⟩ := exists_mem_XHomotopyRectangles_of_mem_support_XHomotopyCoefficient _ R hd'
  rw [stabilizeXOffCenterProjection_apply] at hd
  refine ⟨y.val, d, hd, ?_⟩
  have hM := G.maslovOℤ_stabilizeX_eq_of_isEmpty s x ((mem_XHomotopyRectangles _ _ r).mp hr).1
  have hA := G.collapsedAlexander_stabilizeX_eq_of_mem_XHomotopyRectangles s x hr
  refine Prod.ext ?_ ?_ <;>
    simp only [collapsedMonomialBidegree_fst, collapsedMonomialBidegree_snd,
      Finsupp.degree_mapDomain, map_add, map_sum, Finsupp.degree_single, Finset.sum_const,
      smul_eq_mul, mul_one] <;>
    push_cast <;> omega

/-- *The stabilization coefficient formula preserves the collapsed bigrading.* For the stabilization
splitting the {name}`X`-marking of column {lean}`s` of a diagram with any number of components, the
displayed formula sends a chain of $`\mathit{GC}^-(G')` of collapsed bidegree {lean}`g` to a chain
of $`\mathit{GC}^-(G)` of the same collapsed bidegree over any commutative ring. -/
theorem stabilizeXCoefficientFormula_mem_collapsedBigradedChainMinusPiece
    {g : ℤ × ℤ} {c : GridChainMinus R (n + 1)}
    (hc : c ∈ (G.stabilizeX s.castSucc (G.X s).castSucc s).collapsedBigradedChainMinusPiece R g) :
    Finsupp.mapRange (rename s.predAbove) (map_zero _)
      (G.stabilizeXOffCenterToCenter s R (G.stabilizeXOffCenterProjection s R c)) ∈
      G.collapsedBigradedChainMinusPiece R g := by
  rw [mem_collapsedBigradedChainMinusPiece] at hc ⊢
  intro x e he
  obtain ⟨y, d, hd, h⟩ := G.exists_collapsedMonomialBidegree_eq_of_mem_support s R he
  rw [h, hc y d hd]

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (s : Fin n)

variable (R : Type*) [CommRing R]

/-- *The stabilization coefficient formula preserves the bigrading.* For the stabilization splitting
the {name}`X`-marking of column {lean}`s`, the displayed formula sends a chain of
$`\mathit{GC}^-(G')` homogeneous of bidegree {lean}`g` to a chain of $`\mathit{GC}^-(G)` homogeneous
of the same bidegree over any commutative ring. In characteristic two, this is the component of
{forward_lean (ns := TauCeti.GridDiagram)}`stabilizeXMap`. -/
theorem stabilizeXCoefficientFormula_mem_bigradedChainMinusPiece
    {g : ℤ × ℤ} {c : GridChainMinus R (n + 1)}
    (hc : c ∈ (G.stabilizeX s).bigradedChainMinusPiece R g) :
    Finsupp.mapRange (rename s.predAbove) (map_zero _)
      (G.val.stabilizeXOffCenterToCenter s R (G.val.stabilizeXOffCenterProjection s R c)) ∈
      G.bigradedChainMinusPiece R g := by
  rw [← collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece] at hc ⊢
  rw [val_stabilizeX, GridDiagram.componentCount_stabilizeX] at hc
  exact G.val.stabilizeXCoefficientFormula_mem_collapsedBigradedChainMinusPiece s R hc

end OddComponentGridDiagram

end TauCeti
