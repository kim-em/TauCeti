/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cayley.ConnectionSet
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Vertex-transitive graphs are retracts of Cayley graphs

If a group $`\Gamma` acts transitively on the vertices of a graph $`G` by automorphisms, then $`G`
is a retract of the Cayley graph $`\operatorname{mulCayley}(\operatorname{cayleySet}(\Gamma, G, v))`
for every vertex $`v`: the orbit map $`g \mapsto g \cdot v` is a homomorphism $`r` onto $`G`, and
choosing for each vertex $`x` a group element carrying $`v` to $`x` gives a homomorphism $`f` back
with $`r \circ f = id`. Applied to the automorphism group, every finite vertex-transitive graph on a
nonempty vertex type is a retract of a Cayley graph of a finite group. No connectivity is needed.

## Main results

* {forward}`SimpleGraph.exists_retraction_mulCayley_cayleySet`: a graph with a transitive group
  $`\Gamma` of automorphisms is a retract of
  $`\operatorname{mulCayley}(\operatorname{cayleySet}(\Gamma, G, v))`, the retraction being
  $`g \mapsto g \cdot v`.
* {forward}`SimpleGraph.exists_retraction_mulCayley` (Godsil–Royle, Theorem 3.9.1): a finite
  vertex-transitive graph on a nonempty vertex type is a retract of a Cayley graph
  $`\operatorname{mulCayley}(S)` of a finite group, with $`S` symmetric and $`1 \notin S`.

The proof is adapted from B. Braams, [lean-ASGT](https://github.com/bjbraams/lean-ASGT)
({url}`https://github.com/bjbraams/lean-ASGT`), file ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean
({forward (full := SimpleGraph.exists_retraction_mulCayley)}`exists_retraction_mulCayley`).

## References

* C. Godsil, G. Royle, _Algebraic Graph Theory_, Springer (2001), Theorem 3.9.1, p. 51.
-/

public section

open TauCeti
open scoped Pointwise

universe u

namespace SimpleGraph

/-- If a group {lean}`Γ` acts transitively on the vertices of {lean}`G` by automorphisms, then for
every vertex {lean}`v` the graph {lean}`G` is a retract of the Cayley graph
{lean}`mulCayley (cayleySet Γ G v)`: the orbit map {lean}`mulCayleyOrbitHom G hact v` has a section
that is a graph homomorphism. -/
theorem exists_retraction_mulCayley_cayleySet {Γ : Type*} [Group Γ] {V : Type*}
    (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))
    [MulAction.IsPretransitive Γ V] (v : V) :
    ∃ f : G →g mulCayley (cayleySet Γ G v), ∀ x, mulCayleyOrbitHom G hact v (f x) = x := by
  choose f hf using MulAction.exists_smul_eq Γ v
  refine ⟨⟨f, fun {x y} hxy ↦
    (mulCayley_cayleySet_adj G hact v _ _).2 (by simpa only [hf] using hxy)⟩, ?_⟩
  simpa only [mulCayleyOrbitHom_apply, RelHom.coeFn_mk] using hf

/-- *A vertex-transitive graph is a retract of a Cayley graph* (Godsil–Royle, Theorem 3.9.1). A
finite vertex-transitive graph {lean}`G` on a nonempty vertex type admits a finite group $`\Gamma'`,
a symmetric subset $`S` avoiding $`1` and homomorphisms $`f` from {lean}`G` to {name}`mulCayley`
$`S`, $`r : \operatorname{mulCayley}(S) \to g(G)` with $`r \circ f = id`. Unlike Godsil–Royle,
{lean}`G` need not be connected. For the explicit choice of the automorphism group and its orbit
homomorphism, use {name}`exists_retraction_mulCayley_cayleySet` with $`\Gamma = G \simeq g G`. -/
theorem exists_retraction_mulCayley {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hvt : G.IsVertexTransitive) :
    ∃ (Γ' : Type u) (_ : Group Γ') (_ : Fintype Γ') (S : Set Γ') (f : G →g mulCayley S)
      (r : mulCayley S →g G), S⁻¹ = S ∧ (1 : Γ') ∉ S ∧ ∀ x, r (f x) = x := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hact (g : G ≃g G) ⦃x y : V⦄ (hxy : G.Adj x y) : G.Adj (g • x) (g • y) := by
    simpa only [RelIso.smul_def] using g.map_adj_iff.2 hxy
  have : MulAction.IsPretransitive (G ≃g G) V := isVertexTransitive_iff_isPretransitive.1 hvt
  obtain ⟨f, hrf⟩ := exists_retraction_mulCayley_cayleySet G hact v
  exact ⟨G ≃g G, inferInstance, Fintype.ofFinite _, cayleySet (G ≃g G) G v, f,
    mulCayleyOrbitHom G hact v, inv_cayleySet G hact v, by simp, hrf⟩

end SimpleGraph
