/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The strong product and strong powers of simple graphs

The strong product $`G \boxtimes H` of graphs $`G` on $`V` and $`H` on $`W` is the graph on
$`V \times W` in which distinct pairs $`(a, b)` and $`(a', b')` are adjacent when $`a = a'` or
$`a \sim a'`, and $`b = b'` or $`b \sim b'`: the reflexive closures of the adjacency relations
multiply ({forward}`SimpleGraph.eq_or_strongProd_adj_iff`). It contains the box product
{forward_lean}`G □ H`, and in addition relates pairs that move along an edge in both coordinates at
once. The $`k`-th strong power {forward_lean}`SimpleGraph.strongPow G k` is the graph on words
{forward_lean}`Fin k → V` in which distinct words are adjacent when in every coordinate their
letters are equal or adjacent.

If the vertices of $`G` are the letters of a channel and adjacency means that two letters can be
confused, then two words of length $`k` can be confused exactly when they are adjacent or equal in
{forward_lean (ns := SimpleGraph.Iso)}`strongPow G k`, so the independent sets of the strong powers
are the codes of length $`k` that can be decoded without error. Concatenating such codes gives a
code of the sum of the lengths, which is the supermultiplicativity
$`\alpha(\operatorname{strongPow}(G, a)) \alpha(\operatorname{strongPow}(G, b)) \le \alpha(\operatorname{strongPow}(G, a + b))`
of the independence numbers ({forward}`SimpleGraph.indepNum_mul_le_indepNum_strongPow_add`) on which
Shannon's zero-error capacity rests. The strong product is also the product under which Lovász's
theta function is multiplicative.

## Main definitions

* {forward_lean}`SimpleGraph.strongProd G H`, written $`G \boxtimes H` (scoped in
  {name}`SimpleGraph`): the strong product.
* {forward_lean}`SimpleGraph.strongPow G k`: the $`k`-th strong power, on {forward_lean}`Fin k → V`.
* {forward}`SimpleGraph.Iso.strongProdCongr`: isomorphisms of the factors give an isomorphism of
  strong products.
* {forward}`SimpleGraph.strongPowAddIso`, {forward}`SimpleGraph.strongPowOneIso`,
  {forward}`SimpleGraph.strongPowSuccIso`:
  {forward_lean (ns := SimpleGraph.Iso)}`strongPow G (a + b) ≃g strongPow G a ⊠ strongPow G b`,
  {forward_lean (ns := SimpleGraph.Iso)}`strongPow G 1 ≃g G` and
  {forward_lean (ns := SimpleGraph.Iso)}`strongPow G (k + 1) ≃g strongPow G k ⊠ G` (splitting off
  the last letter).

## Main results

* {forward}`SimpleGraph.eq_or_strongProd_adj_iff`: two pairs are equal or adjacent in
  $`G \boxtimes H` exactly when they are equal or adjacent in each coordinate.
* {forward}`SimpleGraph.boxProd_le_strongProd`: the box product is a subgraph of the strong product.
* {forward}`SimpleGraph.top_strongProd_top`, {forward}`SimpleGraph.bot_strongProd_bot`: the strong
  product of complete graphs is complete and that of edgeless graphs is edgeless.
* {forward}`SimpleGraph.degree_strongProd`, {forward}`SimpleGraph.IsRegularOfDegree.strongProd`: a
  vertex $`(a, b)` of $`G \boxtimes H` has degree $`(\deg a + 1)(\deg b + 1) - 1`.
* {forward}`SimpleGraph.strongPow_zero`: the strong power
  {forward_lean (ns := SimpleGraph.Iso)}`strongPow G 0`, on the one empty word, has no edge.
* {forward}`SimpleGraph.IsIndepSet.strongProd`,
  {forward}`SimpleGraph.indepNum_mul_le_indepNum_strongProd`: products of independent sets are
  independent, so $`\alpha(G) \alpha(H) \le \alpha(G \boxtimes H)`.
* {forward}`SimpleGraph.IsIndepSet.image2_append`,
  {forward}`SimpleGraph.indepNum_mul_le_indepNum_strongPow_add`: concatenations of independent sets
  of strong powers are independent, so
  $`\alpha(\operatorname{strongPow}(G, a)) \alpha(\operatorname{strongPow}(G, b)) \le \alpha(\operatorname{strongPow}(G, a + b))`.

## References

* D. E. Knuth, _The sandwich theorem_, Electron. J. Combin. 1 (1994), #A1, §20.
* C. E. Shannon, _The zero error capacity of a noisy channel_, IRE Trans. Inform. Theory 2
  (1956), 8–19.
-/

public section

open Finset

namespace SimpleGraph

variable {V W V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'} {G₂ : SimpleGraph V} {H₂ : SimpleGraph W}

/-! ### The strong product -/

/-- The strong product of {lean}`G` and {lean}`H`, on $`V \times W`: distinct pairs $`x` and $`y`
are adjacent when {forward_lean}`(x : V × W).1 = (y : V × W).1` or $`x_1` and $`y_1` are
adjacent in $`G`, and {forward_lean}`(x : V × W).2 = (y : V × W).2` or
$`x_2` and $`y_2` are adjacent in $`H`. -/
def strongProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.imp Eq.symm G.adj_symm, h.2.2.imp Eq.symm H.adj_symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- The strong product of simple graphs. -/
scoped infixl:70 " ⊠ " => strongProd

@[simp]
theorem strongProd_adj {x y : V × W} :
    (G ⊠ H).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) :=
  Iff.rfl

/-- Two pairs are equal or adjacent in the strong product exactly when they are equal or adjacent
in each coordinate: the strong product multiplies the reflexive closures of the adjacency
relations. -/
theorem eq_or_strongProd_adj_iff {x y : V × W} :
    x = y ∨ (G ⊠ H).Adj x y ↔ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) := by
  rw [strongProd_adj]
  by_cases h : x = y <;> simp [h]

theorem strongProd_adj_left {a₁ a₂ : V} {b : W} : (G ⊠ H).Adj (a₁, b) (a₂, b) ↔ G.Adj a₁ a₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, and_true, true_or]
  exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h.ne, Or.inr h⟩⟩

theorem strongProd_adj_right {a : V} {b₁ b₂ : W} : (G ⊠ H).Adj (a, b₁) (a, b₂) ↔ H.Adj b₁ b₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, true_and, true_or]
  exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h.ne, Or.inr h⟩⟩

instance [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊠ H).Adj :=
  fun _ _ => decidable_of_iff' _ strongProd_adj

/-- The box product is a subgraph of the strong product. -/
theorem boxProd_le_strongProd : G □ H ≤ G ⊠ H := by
  rintro x y (⟨h, h₂⟩ | ⟨h, h₁⟩)
  · exact ⟨fun hxy => h.ne (congrArg Prod.fst hxy), Or.inr h, Or.inl h₂⟩
  · exact ⟨fun hxy => h.ne (congrArg Prod.snd hxy), Or.inl h₁, Or.inr h⟩

/-- The strong product is monotone in both factors. -/
theorem strongProd_mono (hG : G ≤ G₂) (hH : H ≤ H₂) : G ⊠ H ≤ G₂ ⊠ H₂ :=
  fun _ _ h => ⟨h.1, h.2.1.imp_right (@hG _ _), h.2.2.imp_right (@hH _ _)⟩

/-- The strong product of complete graphs is complete. -/
@[simp]
theorem top_strongProd_top : (⊤ : SimpleGraph V) ⊠ (⊤ : SimpleGraph W) = ⊤ := by
  ext x y
  simp only [strongProd_adj, top_adj]
  exact ⟨And.left, fun h => ⟨h, em _, em _⟩⟩

/-- The strong product of edgeless graphs is edgeless. -/
@[simp]
theorem bot_strongProd_bot : (⊥ : SimpleGraph V) ⊠ (⊥ : SimpleGraph W) = ⊥ := by
  ext x y
  simp only [strongProd_adj, bot_adj, or_false, iff_false, not_and]
  exact fun hxy h₁ h₂ => hxy (Prod.ext h₁ h₂)

/-- Isomorphisms of the factors give an isomorphism of the strong products. -/
def Iso.strongProdCongr (e : G ≃g G') (f : H ≃g H') : G ⊠ H ≃g G' ⊠ H' where
  toEquiv := e.toEquiv.prodCongr f.toEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.prodCongr_apply, Prod.map, strongProd_adj, ne_eq, RelIso.coe_fn_toEquiv,
      Iso.map_adj_iff, Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq]

@[simp]
theorem Iso.strongProdCongr_apply (e : G ≃g G') (f : H ≃g H') (x : V × W) :
    e.strongProdCongr f x = (e x.1, f x.2) :=
  (rfl)

@[simp]
theorem Iso.strongProdCongr_symm_apply (e : G ≃g G') (f : H ≃g H') (x : V' × W') :
    (e.strongProdCongr f).symm x = (e.symm x.1, f.symm x.2) :=
  (rfl)

/-! ### Neighbourhoods and degrees -/

instance strongProdFintypeNeighborSet [DecidableEq V] [DecidableEq W] (x : V × W)
    [Fintype (G.neighborSet x.1)] [Fintype (H.neighborSet x.2)] :
    Fintype ((G ⊠ H).neighborSet x) :=
  Fintype.ofFinset
    (((insert x.1 (G.neighborFinset x.1)) ×ˢ (insert x.2 (H.neighborFinset x.2))).erase x)
    fun y => by
      simp only [mem_neighborSet, strongProd_adj, mem_erase, mem_product, mem_insert,
        mem_neighborFinset, ne_eq]
      rw [eq_comm (a := y), eq_comm (a := y.1), eq_comm (a := y.2)]

/-- The neighbours of {lean}`x` in $`G \boxtimes H` are the pairs, other than {lean}`x`, whose
coordinates are equal or adjacent to those of {lean}`x`. -/
theorem neighborFinset_strongProd [DecidableEq V] [DecidableEq W] (x : V × W)
    [Fintype (G.neighborSet x.1)] [Fintype (H.neighborSet x.2)]
    [Fintype ((G ⊠ H).neighborSet x)] :
    (G ⊠ H).neighborFinset x =
      ((insert x.1 (G.neighborFinset x.1)) ×ˢ (insert x.2 (H.neighborFinset x.2))).erase x :=
  (@Set.toFinset_congr _ _ _ _ (strongProdFintypeNeighborSet x) rfl).trans
    (Set.toFinset_ofFinset _ _)

/-- A vertex $`(a, b)` of the strong product has degree $`(\deg a + 1)(\deg b + 1) - 1`. -/
theorem degree_strongProd (x : V × W) [Fintype (G.neighborSet x.1)]
    [Fintype (H.neighborSet x.2)] [Fintype ((G ⊠ H).neighborSet x)] :
    (G ⊠ H).degree x = (G.degree x.1 + 1) * (H.degree x.2 + 1) - 1 := by
  classical
  simp only [← card_neighborFinset_eq_degree, neighborFinset_strongProd]
  simp [card_product, card_erase_of_mem, card_insert_of_notMem]

/-- If {lean}`G` is {lean}`r`-regular and {lean}`H` is {lean}`s`-regular, then $`G \boxtimes H` is
$`((r + 1)(s + 1) - 1)`-regular. -/
theorem IsRegularOfDegree.strongProd [LocallyFinite G] [LocallyFinite H]
    [LocallyFinite (G ⊠ H)] {r s : ℕ} (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree s) :
    (G ⊠ H).IsRegularOfDegree ((r + 1) * (s + 1) - 1) := fun x => by
  rw [degree_strongProd, hG x.1, hH x.2]

/-! ### Independent sets -/

/-- The product of an independent set of {lean}`G` and an independent set of {lean}`H` is an
independent set of $`G \boxtimes H`. -/
theorem IsIndepSet.strongProd {s : Set V} {t : Set W} (hs : G.IsIndepSet s)
    (ht : H.IsIndepSet t) : (G ⊠ H).IsIndepSet (s ×ˢ t) := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ hxy ⟨-, h₁, h₂⟩
  have h₁ : x.1 = y.1 := h₁.resolve_right fun h => hs hx₁ hy₁ h.ne h
  have h₂ : x.2 = y.2 := h₂.resolve_right fun h => ht hx₂ hy₂ h.ne h
  exact hxy (Prod.ext h₁ h₂)

/-- The independence number is supermultiplicative under the strong product:
$`\alpha(G) \alpha(H) \le \alpha(G \boxtimes H)`. -/
theorem indepNum_mul_le_indepNum_strongProd [Finite V] [Finite W] :
    G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← ht.card_eq, ← card_product]
  refine IsIndepSet.card_le_indepNum ?_
  rw [coe_product]
  exact hs.isIndepSet.strongProd ht.isIndepSet

/-! ### Strong powers -/

/-- The {lean}`k`-th strong power of {lean}`G`, on words {lean}`Fin k → V`: distinct words $`x` and
$`y` are adjacent when for every $`i` the letters {forward_lean}`(x : Fin k → V) i` and
{forward_lean}`(y : Fin k → V) i` are equal or adjacent. -/
def strongPow (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm.symm _ _ h := ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm G.adj_symm⟩
  loopless.irrefl _ h := h.1 rfl

@[simp]
theorem strongPow_adj {k : ℕ} {x y : Fin k → V} :
    (G.strongPow k).Adj x y ↔ x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i) :=
  Iff.rfl

/-- Two words are equal or adjacent in the strong power exactly when their letters are equal or
adjacent in every coordinate. -/
theorem eq_or_strongPow_adj_iff {k : ℕ} {x y : Fin k → V} :
    x = y ∨ (G.strongPow k).Adj x y ↔ ∀ i, x i = y i ∨ G.Adj (x i) (y i) := by
  rw [strongPow_adj]
  by_cases h : x = y <;> simp [h]

instance [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} : DecidableRel (G.strongPow k).Adj :=
  fun _ _ => decidable_of_iff' _ strongPow_adj

/-- The strong power {lean}`strongPow G 0` lives on the single empty word and has no edge. -/
@[simp]
theorem strongPow_zero (G : SimpleGraph V) : G.strongPow 0 = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- The strong powers of a complete graph are complete. -/
@[simp]
theorem strongPow_top (k : ℕ) : (⊤ : SimpleGraph V).strongPow k = ⊤ := by
  ext x y
  simp only [strongPow_adj, top_adj]
  exact ⟨And.left, fun h => ⟨h, fun _ => em _⟩⟩

/-- The strong powers of an edgeless graph are edgeless. -/
@[simp]
theorem strongPow_bot (k : ℕ) : (⊥ : SimpleGraph V).strongPow k = ⊥ := by
  ext x y
  simp only [strongPow_adj, bot_adj, or_false, iff_false, not_and]
  exact fun hxy h => hxy (funext h)

/-- Each strong power is monotone in the graph. -/
theorem strongPow_mono (hG : G ≤ G₂) (k : ℕ) : G.strongPow k ≤ G₂.strongPow k :=
  fun _ _ h => ⟨h.1, fun i => (h.2 i).imp_right (@hG _ _)⟩

variable (G) in
/-- The strong power {lean}`strongPow G (a + b)` is the strong product of {lean}`strongPow G a` and
{lean}`strongPow G b`: a word of length $`a + b` is split into its first {lean}`a` and its last
{lean}`b` letters. -/
def strongPowAddIso (a b : ℕ) : G.strongPow (a + b) ≃g G.strongPow a ⊠ G.strongPow b where
  toEquiv := (Fin.appendEquiv a b).symm
  map_rel_iff' {x y} := by
    rw [strongProd_adj, eq_or_strongPow_adj_iff, eq_or_strongPow_adj_iff, strongPow_adj,
      Fin.forall_fin_add, Equiv.injective _ |>.ne_iff]
    simp

@[simp]
theorem strongPowAddIso_apply (a b : ℕ) (x : Fin (a + b) → V) :
    G.strongPowAddIso a b x = (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j)) :=
  (rfl)

@[simp]
theorem strongPowAddIso_symm_apply (a b : ℕ) (x : (Fin a → V) × (Fin b → V)) :
    (G.strongPowAddIso a b).symm x = Fin.append x.1 x.2 :=
  (rfl)

variable (G) in
/-- The strong power {lean}`strongPow G 1` is isomorphic to {lean}`G`, by reading off the single
letter of a word. -/
def strongPowOneIso : G.strongPow 1 ≃g G where
  toEquiv := Equiv.funUnique (Fin 1) V
  map_rel_iff' {x y} := by
    simp only [strongPow_adj, Equiv.funUnique_apply, Fin.forall_fin_one, ne_eq, funext_iff,
      Fin.default_eq_zero]
    exact ⟨fun h => ⟨h.ne, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩

@[simp]
theorem strongPowOneIso_apply (x : Fin 1 → V) : G.strongPowOneIso x = x 0 :=
  (rfl)

@[simp]
theorem strongPowOneIso_symm_apply (v : V) : G.strongPowOneIso.symm v = fun _ => v :=
  (rfl)

variable (G) in
/-- The strong power {lean}`strongPow G (k + 1)` is the strong product of {lean}`strongPow G k` and
{lean}`G`, by splitting off the last letter of a word. -/
def strongPowSuccIso (k : ℕ) : G.strongPow (k + 1) ≃g G.strongPow k ⊠ G :=
  (G.strongPowAddIso k 1).trans (Iso.strongProdCongr .refl G.strongPowOneIso)

@[simp]
theorem strongPowSuccIso_apply (k : ℕ) (x : Fin (k + 1) → V) :
    G.strongPowSuccIso k x = (Fin.init x, x (Fin.last k)) := by
  ext i
  · simp [strongPowSuccIso, Fin.init, Fin.castSucc]
  · simp only [strongPowSuccIso, RelIso.trans_apply, strongPowAddIso_apply,
      Iso.strongProdCongr_apply, strongPowOneIso_apply]
    exact congrArg x (Fin.ext (by simp))

@[simp]
theorem strongPowSuccIso_symm_apply (k : ℕ) (x : (Fin k → V) × V) :
    (G.strongPowSuccIso k).symm x = Fin.snoc x.1 x.2 := by
  simp [strongPowSuccIso, Fin.append_right_eq_snoc]

/-- Concatenating the words of an independent set of {lean}`strongPow G a` with those of an
independent set of {lean}`strongPow G b` gives an independent set of {lean}`strongPow G (a + b)`. -/
theorem IsIndepSet.image2_append {a b : ℕ} {s : Set (Fin a → V)} {t : Set (Fin b → V)}
    (hs : (G.strongPow a).IsIndepSet s) (ht : (G.strongPow b).IsIndepSet t) :
    (G.strongPow (a + b)).IsIndepSet (Set.image2 Fin.append s t) := by
  have he : Function.uncurry Fin.append = (G.strongPowAddIso a b).symm :=
    funext fun x => (strongPowAddIso_symm_apply a b x).symm
  rw [isIndepSet_iff_isAntichain_adj, ← Set.image_uncurry_prod, he]
  exact ((isIndepSet_iff_isAntichain_adj _).1 (hs.strongProd ht)).image_relEmbedding
    (G.strongPowAddIso a b).symm.toEmbedding

/-- The independence numbers of the strong powers are supermultiplicative:
$`\alpha(\operatorname{strongPow}(G, a)) \alpha(\operatorname{strongPow}(G, b)) \le \alpha(\operatorname{strongPow}(G, a + b))`.
It is the bound for strong products, transported along {name}`strongPowAddIso`. -/
theorem indepNum_mul_le_indepNum_strongPow_add [Finite V] (a b : ℕ) :
    (G.strongPow a).indepNum * (G.strongPow b).indepNum ≤ (G.strongPow (a + b)).indepNum :=
  indepNum_mul_le_indepNum_strongProd.trans_eq (indepNum_congr (G.strongPowAddIso a b)).symm

end SimpleGraph
