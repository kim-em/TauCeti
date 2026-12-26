/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.MatrixRepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonzero cyclic classes from affine $`E_6`, $`E_7` and $`E_8` subgraphs

Let $`G` be a finite simple graph containing a copy of one of the affine diagrams $`E_6`, $`E_7` or
$`E_8`, not necessarily induced. This file shows that the cyclic quotient
$`\Pi^+(G) / [\Pi^+(G), \Pi^+(G)]` of the signless preprojective algebra of $`G`, its zeroth
Hochschild homology, is nonzero in path degree $`6`, $`8` or $`12` respectively, over every
nontrivial commutative ring. For a bipartite graph, such as a tree, $`\Pi^+(G)` is isomorphic to the
additive preprojective algebra of any orientation of $`G`
({name (scope := "TauCeti.RepresentationTheory.Quiver.Preprojective.GraphOrientation")}`SimpleGraph.IsBipartite.signlessPreprojectiveAlgebraEquiv`).

Together with the affine $`D_n` case
({name (scope := "TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Affine.D")}`TauCeti.exists_mem_signlessPreprojectiveGrade_four_notMem_commutatorSubmodule`),
this covers every finite tree which is not a Dynkin diagram, since such a tree contains a copy of an
affine $`D_n`, $`E_6`, $`E_7` or $`E_8`
({name (scope := "TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Affine.Tree")}`SimpleGraph.IsTree.exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule`).
For a quiver whose underlying graph is a tree, Liu and Wang identify the degree-$`(q + 2)` piece of
this cyclic quotient with the second Hochschild cohomology $`\operatorname{HH}^{2,q}` of the
two-dimensional Ginzburg algebra $`\Pi_2(Q)`, which controls the $`A_\infty` deformations of the
zigzag algebra of the tree.

## The representations

The three diagrams are stars, labelled as in {name}`TauCeti.AffineDynkinType.graph`: the trivalent
node is $`0`, and the arms are numbered outwards. The representation puts $`k^m` at every node,
where $`m` is the mark of the trivalent node: $`3`, $`4` and $`6`. At the trivalent node, the
backtracks $`B_1, B_2, B_3` through the three arms are nilpotent integer matrices with
$`B_1 + B_2 + B_3 = 0`, of Jordan types

```
E₆ :  (3), (3), (3)        E₇ :  (2, 2), (4), (4)        E₈ :  (2, 2, 2), (3, 3), (6)
```

so that the matrix $`B` of an arm with $`L` edges has $`c = m / (L + 1)` Jordan blocks of size
$`L + 1`. Write $`N` for the shift sending each basis vector $`e_{i+c}` to $`e_i` and the first $`c`
basis vectors to zero, $`E_r` for the coordinate projection onto the first $`r` basis vectors, and
$`B = P N P^{-1}` with $`P` invertible over $`\mathbb{Z}`. Along the arm, the first arrow away from
the trivalent node is $`N P^{-1}` and the arrow back is $`P E_{m-c}`, so that the backtrack at the
trivalent node is $`P E_{m-c} N P^{-1} = B`. Along the $`s`-th edge of the arm, for $`s \ge 2`, the
arrow away from the trivalent node is $`\pm N`, with signs alternating along the arm, and the arrow
back is $`E_{m-sc}`. At the $`s`-th node of the arm both backtracks are
$`\pm N E_{m-sc} = \pm E_{m-(s+1)c} N`, with opposite signs, and at the end of the arm the backtrack
is $`\pm N E_c = 0`. The representation over a general commutative ring is the image of the one over
$`\mathbb{Z}`. This is Crawley-Boevey's construction of representations of a star-shaped quiver from
matrices in prescribed conjugacy classes with sum zero: each arm carries the flag of images of the
powers of its $`B`.

A product of backtracks at the trivalent node acts there by the corresponding product of the $`B_i`.
The product $`B_1 B_1 B_2` for $`E_6`, $`B_2 B_2 B_2 B_3` for $`E_7` and $`B_1 B_2 B_3 B_3 B_3 B_2`
for $`E_8` has trace one. Since the trace of a representation vanishes on commutators, the class of
this product of backtracks in the cyclic quotient is nonzero. Its path degrees $`6`, $`8` and $`12`
are the degrees of the lowest-degree invariants of the binary tetrahedral, octahedral and
icosahedral groups, which correspond to these diagrams under the McKay correspondence.

## Implementation notes

The matrices at the trivalent node were found by a computer search; for $`E_8` the search was
restricted to matrices compatible with a $`\mathbb{Z}/3`-grading of
$`\mathbb{Z}^6 = \mathbb{Z}^2 \oplus \mathbb{Z}^2 \oplus \mathbb{Z}^2`. The relations, the vanishing
off the edges and the traces are checked by {name}`decide` on the integer matrices.

## Main definitions

* {forward}`TauCeti.affineE6Matrix`, {forward}`TauCeti.affineE7Matrix` and
  {forward}`TauCeti.affineE8Matrix`: the integer matrices of the representations.

## Main results

* {forward}`TauCeti.sum_affineE6Matrix_mul_affineE6Matrix` and its $`E_7` and $`E_8` counterparts:
  the representations satisfy the signless relations.
* {forward}`TauCeti.trace_affineE6Matrix_backtracks` and its $`E_7` and $`E_8` counterparts: the
  product of backtracks at the trivalent node has trace one.
* {forward}`TauCeti.exists_mem_signlessPreprojectiveGrade_six_notMem_commutatorSubmodule`: if $`G`
  contains a copy of the affine diagram $`E_6`, some element of path degree six of $`\Pi^+(G)` does
  not lie in $`[\Pi^+(G), \Pi^+(G)]`.
* {forward}`TauCeti.exists_mem_signlessPreprojectiveGrade_eight_notMem_commutatorSubmodule`: the
  same for affine $`E_7`, in path degree eight.
* {forward}`TauCeti.exists_mem_signlessPreprojectiveGrade_twelve_notMem_commutatorSubmodule`: the
  same for affine $`E_8`, in path degree twelve.

## References

* Y. Liu and Z. Wang, _A-infinity deformations of zigzag algebras via Ginzburg dg algebras_,
  https://arxiv.org/abs/2301.06757, for the role of the cyclic quotient of the preprojective
  algebra.
* W. Crawley-Boevey and M. P. Holland, _Noncommutative deformations of Kleinian singularities_,
  Duke Math. J. 92 (1998), for the preprojective algebra of an extended Dynkin quiver and the
  Kleinian singularities.
* W. Crawley-Boevey, *On matrices in prescribed conjugacy classes with no common invariant
  subspace and sum zero*, Duke Math. J. 118 (2003), for the representations of star-shaped
  quivers built from arm flags of matrices with sum zero.
-/

public section

namespace TauCeti

open _root_.Matrix

universe u w

/-! ### The arm matrices -/

/-- The shift $`N` on $`\mathbb{Z}^m` sending the basis vector $`e_{i+c}` to $`e_i` and the first
{lean}`c` basis vectors to zero. -/
private def armShift (m c : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  of fun i j => if (j : ℕ) = i + c then 1 else 0

/-- The coordinate projection of $`\mathbb{Z}^m` onto the span of its first {lean}`r` basis vectors.
-/
private def armProj (m r : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  of fun i j => if i = j ∧ (i : ℕ) < r then 1 else 0

variable {k : Type w} [CommRing k] {V : Type u} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-! ### Affine $`E_6` -/

/-- The integer matrix assigned to the arrow $`i \to j` of the doubled affine diagram $`E_6` by the
representation of this file; it is zero unless {lean}`i` and {lean}`j` are adjacent. -/
def affineE6Matrix (i j : Fin AffineDynkinType.E6.nodes) : Matrix (Fin 3) (Fin 3) ℤ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 1 => armShift 3 1
  | 1, 0 => armProj 3 2
  | 1, 2 => -armShift 3 1
  | 2, 1 => armProj 3 1
  | 0, 3 => !![0, 0, 1; 1, 0, 0; 0, 0, 0]
  | 3, 0 => !![0, 0, 0; -1, 0, 0; 0, 1, 0]
  | 3, 4 => -armShift 3 1
  | 4, 3 => armProj 3 1
  | 0, 5 => !![-1, 0, 0; 0, 1, 0; 0, 0, 0]
  | 5, 0 => !![0, -1, 0; 0, 0, 0; 1, 0, 0]
  | 5, 6 => -armShift 3 1
  | 6, 5 => armProj 3 1
  | _, _ => 0

/-- The matrices of the affine $`E_6` representation vanish off the edges of the diagram. -/
@[simp]
theorem affineE6Matrix_eq_zero_of_not_adj {i j : Fin AffineDynkinType.E6.nodes}
    (h : ¬AffineDynkinType.E6.graph.Adj i j) : affineE6Matrix i j = 0 := by
  revert i j
  simp only [AffineDynkinType.graph_E6_adj]
  decide

/-- The matrices of the affine $`E_6` representation satisfy the signless relations: the
backtracks at every node sum to zero. -/
theorem sum_affineE6Matrix_mul_affineE6Matrix (v : Fin AffineDynkinType.E6.nodes) :
    ∑ w, affineE6Matrix w v * affineE6Matrix v w = 0 := by
  revert v
  decide

/-- In the affine $`E_6` representation, the product of the backtracks at the trivalent node $`0`
through the nodes $`1`, $`1` and $`3`, in this order, has trace one. -/
theorem trace_affineE6Matrix_backtracks :
    trace ((affineE6Matrix 1 0 * affineE6Matrix 0 1) * (affineE6Matrix 1 0 * affineE6Matrix 0 1) *
      (affineE6Matrix 3 0 * affineE6Matrix 0 3)) = 1 := by
  decide

/-- *Graphs containing an affine $`E_6` have nonzero cyclic classes in degree six.* If {lean}`G`
contains a copy of the affine diagram $`E_6`, not necessarily induced, then over every nontrivial
commutative ring some element of path degree six of the signless preprojective algebra $`\Pi^+(G)`
does not lie in the commutator submodule $`[\Pi^+(G), \Pi^+(G)]`: its class in the cyclic quotient
is nonzero.

The element is the product of the backtracks $`0 \to 1 \to 0`, $`0 \to 1 \to 0` and $`0 \to 3 \to 0`
at the image of the trivalent node $`0`; its image under the representation of this file has trace
one. -/
theorem exists_mem_signlessPreprojectiveGrade_six_notMem_commutatorSubmodule [Nontrivial k]
    (hG : AffineDynkinType.E6.graph.IsContained G) :
    ∃ x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) 6,
      x ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver G)) := by
  obtain ⟨f⟩ := hG
  simpa using exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule_of_trace_eq_one
    k f affineE6Matrix (fun _ _ ↦ affineE6Matrix_eq_zero_of_not_adj)
    sum_affineE6Matrix_mul_affineE6Matrix (c := 0)
    [⟨1, (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
      ⟨1, (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
      ⟨3, (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩]
    (by simpa [mul_assoc] using trace_affineE6Matrix_backtracks)

/-! ### Affine $`E_7` -/

/-- The integer matrix assigned to the arrow $`i \to j` of the doubled affine diagram $`E_7` by the
representation of this file; it is zero unless {lean}`i` and {lean}`j` are adjacent. -/
def affineE7Matrix (i j : Fin AffineDynkinType.E7.nodes) : Matrix (Fin 4) (Fin 4) ℤ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 1 => armShift 4 2
  | 1, 0 => armProj 4 2
  | 0, 2 => !![0, -1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 0, 0]
  | 2, 0 => !![0, 0, 0, 0; 0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0]
  | 2, 3 => -armShift 4 1
  | 3, 2 => armProj 4 2
  | 3, 4 => armShift 4 1
  | 4, 3 => armProj 4 1
  | 0, 5 => !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]
  | 5, 0 => !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; -1, 0, 0, 0]
  | 5, 6 => -armShift 4 1
  | 6, 5 => armProj 4 2
  | 6, 7 => armShift 4 1
  | 7, 6 => armProj 4 1
  | _, _ => 0

/-- The matrices of the affine $`E_7` representation vanish off the edges of the diagram. -/
@[simp]
theorem affineE7Matrix_eq_zero_of_not_adj {i j : Fin AffineDynkinType.E7.nodes}
    (h : ¬AffineDynkinType.E7.graph.Adj i j) : affineE7Matrix i j = 0 := by
  revert i j
  simp only [AffineDynkinType.graph_E7_adj]
  decide

/-- The matrices of the affine $`E_7` representation satisfy the signless relations: the
backtracks at every node sum to zero. -/
theorem sum_affineE7Matrix_mul_affineE7Matrix (v : Fin AffineDynkinType.E7.nodes) :
    ∑ w, affineE7Matrix w v * affineE7Matrix v w = 0 := by
  revert v
  decide

/-- In the affine $`E_7` representation, the product of the backtracks at the trivalent node $`0`
through the nodes $`2`, $`2`, $`2` and $`5`, in this order, has trace one. -/
theorem trace_affineE7Matrix_backtracks :
    trace ((affineE7Matrix 2 0 * affineE7Matrix 0 2) * (affineE7Matrix 2 0 * affineE7Matrix 0 2) *
      (affineE7Matrix 2 0 * affineE7Matrix 0 2) *
      (affineE7Matrix 5 0 * affineE7Matrix 0 5)) = 1 := by
  decide

/-- *Graphs containing an affine $`E_7` have nonzero cyclic classes in degree eight.* If {lean}`G`
contains a copy of the affine diagram $`E_7`, not necessarily induced, then over every nontrivial
commutative ring some element of path degree eight of the signless preprojective algebra $`\Pi^+(G)`
does not lie in the commutator submodule $`[\Pi^+(G), \Pi^+(G)]`: its class in the cyclic quotient
is nonzero.

The element is the product of three backtracks $`0 \to 2 \to 0` and the backtrack $`0 \to 5 \to 0`
at the image of the trivalent node $`0`; its image under the representation of this file has trace
one. -/
theorem exists_mem_signlessPreprojectiveGrade_eight_notMem_commutatorSubmodule [Nontrivial k]
    (hG : AffineDynkinType.E7.graph.IsContained G) :
    ∃ x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) 8,
      x ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver G)) := by
  obtain ⟨f⟩ := hG
  simpa using exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule_of_trace_eq_one
    k f affineE7Matrix (fun _ _ ↦ affineE7Matrix_eq_zero_of_not_adj)
    sum_affineE7Matrix_mul_affineE7Matrix (c := 0)
    [⟨2, (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
      ⟨2, (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
      ⟨2, (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
      ⟨5, (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩]
    (by simpa [mul_assoc] using trace_affineE7Matrix_backtracks)

/-! ### Affine $`E_8` -/

/-- The integer matrix assigned to the arrow $`i \to j` of the doubled affine diagram $`E_8` by the
representation of this file; it is zero unless {lean}`i` and {lean}`j` are adjacent. -/
def affineE8Matrix (i j : Fin AffineDynkinType.E8.nodes) : Matrix (Fin 6) (Fin 6) ℤ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 1 => !![0, 0, 0, 0, 0, -1;
               0, 0, 0, -1, 0, 1;
               -1, 0, 0, 1, 0, 0;
               0, 0, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0]
  | 1, 0 => !![0, 0, 0, 0, 0, 0;
               -1, 0, 0, 0, 0, 0;
               -1, -1, -1, 0, 0, 0;
               0, 0, 0, 0, 0, 0;
               -1, -1, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0]
  | 0, 2 => !![-1, 1, 0, 0, 0, 0;
               0, 0, 0, 0, -1, 1;
               0, 0, 0, 0, -1, 0;
               0, 0, -1, 1, 0, 0;
               0, 0, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0]
  | 2, 0 => !![0, -1, 0, 0, 0, 0;
               0, -1, 1, 0, 0, 0;
               1, 0, 0, 0, 0, 0;
               1, 0, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0;
               0, 0, 0, 1, 0, 0]
  | 2, 3 => -armShift 6 2
  | 3, 2 => armProj 6 2
  | 0, 4 => !![0, 0, 0, 1, 0, 0;
               1, -1, 0, 0, 0, 0;
               0, 0, 0, 0, -1, 1;
               0, 0, 1, 0, 0, 0;
               0, -1, 0, 0, 0, 0;
               0, 0, 0, 0, 0, 0]
  | 4, 0 => !![0, 0, 1, 0, 0, 0;
               0, 0, 0, 0, 0, 0;
               0, 0, 0, 0, 1, 0;
               0, 1, 0, 0, 0, 0;
               -1, 0, 0, 0, 0, 0;
               -1, 0, 0, 1, 0, 0]
  | 4, 5 => -armShift 6 1
  | 5, 4 => armProj 6 4
  | 5, 6 => armShift 6 1
  | 6, 5 => armProj 6 3
  | 6, 7 => -armShift 6 1
  | 7, 6 => armProj 6 2
  | 7, 8 => armShift 6 1
  | 8, 7 => armProj 6 1
  | _, _ => 0

/-- The matrices of the affine $`E_8` representation vanish off the edges of the diagram. -/
@[simp]
theorem affineE8Matrix_eq_zero_of_not_adj {i j : Fin AffineDynkinType.E8.nodes}
    (h : ¬AffineDynkinType.E8.graph.Adj i j) : affineE8Matrix i j = 0 := by
  revert i j
  simp only [AffineDynkinType.graph_E8_adj]
  decide

/-- The matrices of the affine $`E_8` representation satisfy the signless relations: the
backtracks at every node sum to zero. -/
theorem sum_affineE8Matrix_mul_affineE8Matrix (v : Fin AffineDynkinType.E8.nodes) :
    ∑ w, affineE8Matrix w v * affineE8Matrix v w = 0 := by
  revert v
  decide

/-- In the affine $`E_8` representation, the product of the backtracks at the trivalent node $`0`
through the nodes $`1`, $`2`, $`4`, $`4`, $`4` and $`2`, in this order, has trace one. -/
theorem trace_affineE8Matrix_backtracks :
    trace ((affineE8Matrix 1 0 * affineE8Matrix 0 1) * (affineE8Matrix 2 0 * affineE8Matrix 0 2) *
      (affineE8Matrix 4 0 * affineE8Matrix 0 4) * (affineE8Matrix 4 0 * affineE8Matrix 0 4) *
      (affineE8Matrix 4 0 * affineE8Matrix 0 4) *
      (affineE8Matrix 2 0 * affineE8Matrix 0 2)) = 1 := by
  decide

/-- *Graphs containing an affine $`E_8` have nonzero cyclic classes in degree twelve.* If {lean}`G`
contains a copy of the affine diagram $`E_8`, not necessarily induced, then over every nontrivial
commutative ring some element of path degree twelve of the signless preprojective algebra
$`\Pi^+(G)` does not lie in the commutator submodule $`[\Pi^+(G), \Pi^+(G)]`: its class in the
cyclic quotient is nonzero.

The element is the product of the backtracks through the nodes $`1`, $`2`, $`4`, $`4`, $`4`, $`2` at
the image of the trivalent node $`0`; its image under the representation of this file has trace one.
-/
theorem exists_mem_signlessPreprojectiveGrade_twelve_notMem_commutatorSubmodule [Nontrivial k]
    (hG : AffineDynkinType.E8.graph.IsContained G) :
    ∃ x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) 12,
      x ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver G)) := by
  obtain ⟨f⟩ := hG
  simpa using exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule_of_trace_eq_one
    k f affineE8Matrix (fun _ _ ↦ affineE8Matrix_eq_zero_of_not_adj)
    sum_affineE8Matrix_mul_affineE8Matrix (c := 0)
    [⟨1, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
      ⟨2, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
      ⟨4, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
      ⟨4, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
      ⟨4, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
      ⟨2, (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩]
    (by simpa [mul_assoc] using trace_affineE8Matrix_backtracks)

end TauCeti
