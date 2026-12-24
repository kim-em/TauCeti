/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product of simple graphs

The tensor product (also called the direct, categorical or Kronecker product) of graphs $`G` on $`V`
and $`H` on $`W` is the graph on $`V \times W` in which $`(a, b)` and $`(a', b')` are adjacent when
$`a \sim a'` in $`G` and $`b \sim b'` in $`H`. Its neighbourhoods are the products of the
neighbourhoods of the factors, so degrees multiply, and its adjacency matrix is the Kronecker
product $`A_G \otimes_k A_H`. Hence, for finite graphs, the adjacency spectrum of the tensor product
is the multiset of the products $`\theta \eta` of an adjacency eigenvalue $`\theta` of $`G` and an
adjacency eigenvalue $`\eta` of $`H`.

## Main definitions

* {forward_lean}`SimpleGraph.tensorProd G H`: the tensor product, on $`V \times W`.
* {forward}`SimpleGraph.Hom.tensorProdFst`, {forward}`SimpleGraph.Hom.tensorProdSnd`,
  {forward}`SimpleGraph.Hom.tensorProdLift`: projections and pairing for its universal property.

## Main results

* {forward}`SimpleGraph.tensorProd_adj`: the adjacency relation.
* {forward}`SimpleGraph.tensorProd_bot`, {forward}`SimpleGraph.bot_tensorProd`,
  {forward}`SimpleGraph.tensorProd_mono`: a tensor product with an edgeless graph is edgeless, and
  the tensor product is monotone.
* {forward}`SimpleGraph.neighborSet_tensorProd`, {forward}`SimpleGraph.neighborFinset_tensorProd`,
  {forward}`SimpleGraph.degree_tensorProd`, {forward}`SimpleGraph.IsRegularOfDegree.tensorProd`:
  neighbourhoods are products of neighbourhoods and degrees multiply.
* {forward}`SimpleGraph.adjMatrix_tensorProd`: $`A(G \times H) = A_G \otimes_k A_H`.
* {forward}`SimpleGraph.adjSpectrum_tensorProd`: the adjacency spectrum is the multiset of pairwise
  products.

The definition, the degree formula and the adjacency matrix are adapted from
{forward_lean (ns := SimpleGraph.Hom)}`tensorProd`,
{forward (full := SimpleGraph.degree_tensorProd)}`degree_tensorProd` and
{forward (full := SimpleGraph.adjMatrix_tensorProd)}`adjMatrix_tensorProd` in
[ASGT/GraphSpectra/Families.lean](https://github.com/bjbraams/lean-ASGT/blob/main/ASGT/GraphSpectra/Families.lean)
of B. Braams, [lean-ASGT](https://github.com/bjbraams/lean-ASGT),
{url}`https://github.com/bjbraams/lean-ASGT`.

## References

* A. E. Brouwer, W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012, §1.4.7,
  p. 10.
-/

public section

open Finset Matrix Polynomial
open scoped Kronecker

namespace SimpleGraph

variable {V W : Type*} {G G₂ : SimpleGraph V} {H H₂ : SimpleGraph W}

/-- The *tensor product* (direct, categorical or Kronecker product) of two simple graphs: the graph
on $`V \times W` in which $`(a, b)` and $`(a', b')` are adjacent when $`a` and $`a'` are adjacent in
{lean}`G` and $`b` and $`b'` are adjacent in {lean}`H`. -/
def tensorProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Two pairs are adjacent in the tensor product exactly when they are adjacent in both
coordinates. -/
@[simp]
theorem tensorProd_adj {p q : V × W} :
    (G.tensorProd H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 :=
  Iff.rfl

instance [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.tensorProd H).Adj :=
  fun _ _ => decidable_of_iff' _ tensorProd_adj

/-- The tensor product is monotone in both factors. -/
theorem tensorProd_mono (hG : G ≤ G₂) (hH : H ≤ H₂) : G.tensorProd H ≤ G₂.tensorProd H₂ :=
  fun _ _ h => ⟨hG h.1, hH h.2⟩

/-- The tensor product with an edgeless graph on the right is edgeless. -/
@[simp]
theorem tensorProd_bot (G : SimpleGraph V) : G.tensorProd (⊥ : SimpleGraph W) = ⊥ := by
  ext p q
  simp only [tensorProd_adj, bot_adj, and_false]

/-- The tensor product with an edgeless graph on the left is edgeless. -/
@[simp]
theorem bot_tensorProd (H : SimpleGraph W) : (⊥ : SimpleGraph V).tensorProd H = ⊥ := by
  ext p q
  simp only [tensorProd_adj, bot_adj, false_and]

/-! ### The universal property -/

/-- The first projection from the tensor product is a graph homomorphism. -/
def Hom.tensorProdFst (G : SimpleGraph V) (H : SimpleGraph W) : G.tensorProd H →g G where
  toFun := Prod.fst
  map_rel' h := (tensorProd_adj.mp h).1

/-- The second projection from the tensor product is a graph homomorphism. -/
def Hom.tensorProdSnd (G : SimpleGraph V) (H : SimpleGraph W) : G.tensorProd H →g H where
  toFun := Prod.snd
  map_rel' h := (tensorProd_adj.mp h).2

/-- The first projection acts on vertices by taking the first coordinate. -/
@[simp]
theorem Hom.tensorProdFst_apply (p : V × W) : Hom.tensorProdFst G H p = p.1 := (rfl)

/-- The second projection acts on vertices by taking the second coordinate. -/
@[simp]
theorem Hom.tensorProdSnd_apply (p : V × W) : Hom.tensorProdSnd G H p = p.2 := (rfl)

variable {U : Type*} {K : SimpleGraph U}

/-- Pair two graph homomorphisms with a common source into the tensor product. -/
def Hom.tensorProdLift (f : K →g G) (g : K →g H) : K →g G.tensorProd H where
  toFun x := (f x, g x)
  map_rel' h := tensorProd_adj.mpr ⟨f.map_adj h, g.map_adj h⟩

/-- Pairing acts on vertices by pairing their images. -/
@[simp]
theorem Hom.tensorProdLift_apply (f : K →g G) (g : K →g H) (x : U) :
    f.tensorProdLift g x = (f x, g x) := (rfl)

/-- The first projection of a pairing is its first homomorphism. -/
@[simp]
theorem Hom.tensorProdFst_comp_tensorProdLift (f : K →g G) (g : K →g H) :
    (Hom.tensorProdFst G H).comp (f.tensorProdLift g) = f := by
  ext x
  simp only [RelHom.comp_apply, tensorProdLift_apply, tensorProdFst_apply]

/-- The second projection of a pairing is its second homomorphism. -/
@[simp]
theorem Hom.tensorProdSnd_comp_tensorProdLift (f : K →g G) (g : K →g H) :
    (Hom.tensorProdSnd G H).comp (f.tensorProdLift g) = g := by
  ext x
  simp only [RelHom.comp_apply, tensorProdLift_apply, tensorProdSnd_apply]

/-- A homomorphism into the tensor product is uniquely determined by its two projections. -/
theorem Hom.tensorProdLift_unique (f : K →g G) (g : K →g H) (k : K →g G.tensorProd H)
    (hfst : (Hom.tensorProdFst G H).comp k = f)
    (hsnd : (Hom.tensorProdSnd G H).comp k = g) : k = f.tensorProdLift g := by
  apply RelHom.ext
  intro x
  rw [tensorProdLift_apply]
  apply Prod.ext
  · simpa only [RelHom.comp_apply, tensorProdFst_apply] using DFunLike.congr_fun hfst x
  · simpa only [RelHom.comp_apply, tensorProdSnd_apply] using DFunLike.congr_fun hsnd x

/-! ### Neighbourhoods and degrees -/

/-- The neighbours of {lean}`p` in the tensor product are the pairs of a neighbour of {lean}`p.1`
and a neighbour of {lean}`p.2`. -/
theorem neighborSet_tensorProd (p : V × W) :
    (G.tensorProd H).neighborSet p = G.neighborSet p.1 ×ˢ H.neighborSet p.2 := by
  ext q
  simp only [mem_neighborSet, tensorProd_adj, Set.mem_prod]

instance tensorProdFintypeNeighborSet (p : V × W) [Fintype (G.neighborSet p.1)]
    [Fintype (H.neighborSet p.2)] : Fintype ((G.tensorProd H).neighborSet p) :=
  Fintype.ofFinset (G.neighborFinset p.1 ×ˢ H.neighborFinset p.2) fun q => by
    simp only [mem_product, mem_neighborFinset, mem_neighborSet, tensorProd_adj]

/-- The neighbours of {lean}`p` in the tensor product form the product of the neighbour finsets of
its coordinates. -/
theorem neighborFinset_tensorProd (p : V × W) [Fintype (G.neighborSet p.1)]
    [Fintype (H.neighborSet p.2)] [Fintype ((G.tensorProd H).neighborSet p)] :
    (G.tensorProd H).neighborFinset p = G.neighborFinset p.1 ×ˢ H.neighborFinset p.2 := by
  simp only [neighborFinset, neighborSet_tensorProd, Set.toFinset_prod]

/-- Degrees multiply in the tensor product. -/
theorem degree_tensorProd (p : V × W) [Fintype (G.neighborSet p.1)]
    [Fintype (H.neighborSet p.2)] [Fintype ((G.tensorProd H).neighborSet p)] :
    (G.tensorProd H).degree p = G.degree p.1 * H.degree p.2 := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_tensorProd, card_product]

/-- If {lean}`G` is {lean}`r`-regular and {lean}`H` is {lean}`s`-regular, then their tensor product
is {lean}`r * s`-regular. -/
theorem IsRegularOfDegree.tensorProd [LocallyFinite G] [LocallyFinite H]
    [LocallyFinite (G.tensorProd H)] {r s : ℕ} (hG : G.IsRegularOfDegree r)
    (hH : H.IsRegularOfDegree s) : (G.tensorProd H).IsRegularOfDegree (r * s) := fun p => by
  rw [degree_tensorProd, hG p.1, hH p.2]

/-! ### The adjacency matrix and its spectrum -/

/-- The adjacency matrix of the tensor product is the Kronecker product of the adjacency
matrices of the factors: $`A(G \times H) = A_G \otimes_k A_H`. -/
theorem adjMatrix_tensorProd (R : Type*) [MulZeroOneClass R] [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    (G.tensorProd H).adjMatrix R = G.adjMatrix R ⊗ₖ H.adjMatrix R := by
  ext p q
  simp only [kroneckerMap_apply, adjMatrix_apply, tensorProd_adj, ite_and, ite_mul, one_mul,
    zero_mul]

/-- *Spectrum of the tensor product.* The adjacency spectrum of the tensor product of two finite
graphs is the multiset of the products of an adjacency eigenvalue of {lean}`G` and an adjacency
eigenvalue of {lean}`H`. -/
theorem adjSpectrum_tensorProd [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.tensorProd H).adjSpectrum =
      (G.adjSpectrum ×ˢ H.adjSpectrum).map fun p ↦ p.1 * p.2 := by
  rw [adjSpectrum_eq_roots_charpoly, adjMatrix_tensorProd,
    charpoly_kronecker_of_splits (G.isHermitian_adjMatrix ℝ).splits_charpoly
      (H.isHermitian_adjMatrix ℝ).splits_charpoly,
    roots_multiset_prod_X_sub_C, ← adjSpectrum_eq_roots_charpoly, ← adjSpectrum_eq_roots_charpoly]

end SimpleGraph
