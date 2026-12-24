/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Threshold
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum
import TauCeti.Data.Fintype.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian spectrum of a threshold graph

The Laplacian eigenvalues $`\nu_1 \ge \cdots \ge \nu_n` of a threshold graph are its conjugate
degrees: $`\nu_j = d^*_j`, the number of vertices of degree at least $`j` (Merris). In the indexing
of {name}`SimpleGraph.lapEigenvalues`, which starts at $`0`, this reads
$`\operatorname{lapEigenvalues}(G, j) = \operatorname{conjDegree}(G, j + 1)`.

The proof is by induction on the number of vertices. A threshold graph has a vertex $`x` that is
isolated or dominating ({name}`SimpleGraph.IsThreshold.exists_isolated_or_universal`), and deleting
it leaves a threshold graph. If $`x` is isolated, both the Laplacian spectrum
({name}`SimpleGraph.lapSpectrum_eq_cons_of_isIsolated`) and the list of conjugate degrees
({name}`SimpleGraph.conjDegree_induce_compl_singleton_of_isIsolated`) gain a final $`0`, and the
sorted eigenvalues are read off the spectrum
({name}`SimpleGraph.lapEigenvalues_eq_of_lapSpectrum_eq`). If $`x` is dominating, it is isolated in
the complement, which is again a threshold graph; the Laplacian eigenvalues
({name}`SimpleGraph.lapEigenvalues_compl`) and the conjugate degrees
({name}`SimpleGraph.conjDegree_compl_add`) of the complement are obtained from those of $`G` by the
same rule $`k \mapsto n - k` with the order reversed.

## Main results

* {forward}`SimpleGraph.IsThreshold.lapEigenvalues_eq`: $`\nu_j = d^*_j` for a threshold graph.

## References

* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Springer Universitext, 2012,
  Proposition 3.11.1, p. 53.
* R. Merris, _Degree maximal graphs are Laplacian integral_, Linear Algebra Appl. 199 (1994),
  381–389.

The proofs were written with AI assistance (Claude).
-/

public section

open Finset

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adding an isolated vertex {lean}`x` to a graph whose Laplacian eigenvalues are its conjugate
degrees gives a graph with the same property: both lists gain a final $`0`. -/
private theorem lapEigenvalues_eq_conjDegree_of_isIsolated {x : V} (hx : G.IsIsolated x)
    (h : ∀ j, (G.induce {x}ᶜ).lapEigenvalues j = (G.induce {x}ᶜ).conjDegree (j + 1))
    (j : Fin (Fintype.card V)) : G.lapEigenvalues j = G.conjDegree (j + 1) := by
  have hcard : Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [Fintype.card_compl_set, Set.card_singleton]
    have := Fintype.card_pos_iff.2 ⟨x⟩
    omega
  refine G.lapEigenvalues_eq_of_lapSpectrum_eq (f := fun k ↦ (G.conjDegree (k + 1) : ℝ))
    (fun a b hab ↦ Nat.cast_le.2 (G.conjDegree_antitone (by omega))) ?_ j
  rw [G.lapSpectrum_eq_cons_of_isIsolated hx, lapSpectrum_eq_map_lapEigenvalues,
    ← hcard, Multiset.range_succ, Multiset.map_cons, Nat.cast_eq_zero.2
      (G.conjDegree_eq_zero_of_card_le (by omega)), ← Fin.univ_val_map_eq_map_range]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  rw [h, G.conjDegree_induce_compl_singleton_of_isIsolated hx]

/-- If the Laplacian eigenvalues of $`G^c` are its conjugate degrees, so are those of {lean}`G`:
both lists transform by $`k \mapsto n - k` with the order reversed. -/
private theorem lapEigenvalues_eq_conjDegree_of_compl
    (h : ∀ i, Gᶜ.lapEigenvalues i = Gᶜ.conjDegree (i + 1)) (j : Fin (Fintype.card V)) :
    G.lapEigenvalues j = G.conjDegree (j + 1) := by
  rcases Nat.lt_or_ge ((j : ℕ) + 1) (Fintype.card V) with hj | hj
  · have hij : (Fintype.card V - 2 - j) + j + 2 = Fintype.card V := by omega
    have h1 := G.lapEigenvalues_compl (i := ⟨Fintype.card V - 2 - j, by omega⟩) (j := j) hij
    rw [h, Fin.val_mk] at h1
    have h2 : (Gᶜ.conjDegree (Fintype.card V - 2 - j + 1) : ℝ) + G.conjDegree (j + 1) =
        Fintype.card V := by
      exact_mod_cast G.conjDegree_compl_add (by omega)
    linarith
  · rw [G.lapEigenvalues_eq_zero_of_add_one_eq (by omega),
      G.conjDegree_eq_zero_of_card_le (by omega), Nat.cast_zero]

/-- The theorem {forward}`SimpleGraph.IsThreshold.lapEigenvalues_eq`, by induction on the number
{lean}`n` of vertices: a threshold graph has an isolated vertex, or a dominating vertex, which is
isolated in the complement. -/
private theorem lapEigenvalues_eq_conjDegree_of_card_eq (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsThreshold →
        ∀ j : Fin (Fintype.card V), G.lapEigenvalues j = G.conjDegree (j + 1) := by
  induction n with
  | zero =>
    intro V _ _ G _ hn _ j
    exact absurd j.isLt (by omega)
  | succ n ih =>
    intro V _ _ G _ hn hG
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨x, -, hx⟩ := hG.exists_isolated_or_universal univ_nonempty
    have hcard : Fintype.card ({x}ᶜ : Set V) = n := by
      rw [Fintype.card_compl_set, Set.card_singleton]
      omega
    rcases hx with hx | hx
    · exact G.lapEigenvalues_eq_conjDegree_of_isIsolated
        (fun y hxy ↦ hx y (mem_univ y) (G.ne_of_adj hxy).symm hxy) (ih _ hcard (hG.induce _))
    · exact G.lapEigenvalues_eq_conjDegree_of_compl
        (Gᶜ.lapEigenvalues_eq_conjDegree_of_isIsolated
          (isIsolated_compl_iff_isUniversal.2 fun y hxy ↦ hx y (mem_univ y) hxy.symm)
          (ih _ hcard (hG.compl.induce _)))

/-- *Merris's theorem.* The Laplacian eigenvalues of a threshold graph are its conjugate degrees:
$`\nu_j = d^*_j` for every {lean}`j`, where $`\nu_1 \ge \cdots \ge \nu_n` and $`d^*_j` is the number
of vertices of degree at least {lean}`j` (here at the index $`j - 1`). -/
theorem IsThreshold.lapEigenvalues_eq (hG : G.IsThreshold) (j : Fin (Fintype.card V)) :
    G.lapEigenvalues j = G.conjDegree (j.val + 1) :=
  lapEigenvalues_eq_conjDegree_of_card_eq _ G rfl hG j

end SimpleGraph
