/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.Order.RelIso.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on the fractional chromatic number

For a graph $`G` on $`n` vertices with independence number $`\alpha` and chromatic number $`\chi`,
the fractional chromatic number satisfies $`n / \alpha \le \chi_f \le \chi`. Summing the covering
constraints of a fractional colouring $`w` gives $`n \le \alpha \Sigma_s w s`, since every set of
nonzero weight is a coclique and so has at most $`\alpha` vertices. A proper colouring with $`k`
colours is a homomorphism into the complete graph on $`k` vertices, so homomorphism monotonicity and
the vertex-count bound give $`\chi_f \le k`.

## Main results

* {forward}`SimpleGraph.IsFractionalColoring.card_le_indepNum_mul_sum`: $`n \le \alpha \Sigma_s w s`
  for every fractional colouring $`w`.
* {forward}`SimpleGraph.Coloring.fractionalChromaticNumber_le`,
  {forward}`SimpleGraph.Colorable.fractionalChromaticNumber_le`: a proper colouring with $`k`
  colours gives $`\chi_f \le k`.
* {forward}`SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber`:
  $`n / \alpha \le \chi_f \le \chi`.
* {forward}`SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq`: $`\chi_f = n / \alpha` for
  vertex-transitive graphs, by weighting the automorphic translates of a maximum coclique.

## References

* C. Godsil, G. Royle, _Algebraic Graph Theory_, Springer GTM 207, 2001, §7.1, p. 136, and
  Corollaries 7.5.2 and 7.5.3, p. 142.

The bounds are adapted from lean-ASGT, {url}`https://github.com/bjbraams/lean-ASGT`, file
[ASGT/CocliquesColouringsAndTheta/Colouring.lean](https://github.com/bjbraams/lean-ASGT/blob/HEAD/ASGT/CocliquesColouringsAndTheta/Colouring.lean)
(the source's lemma bounding $`|V| / \alpha(G)` by the total weight of a fractional colouring,
{forward (full := SimpleGraph.card_div_indepNum_le_fractionalChromaticNumber)}`card_div_indepNum_le_fractionalChromaticNumber`,
{forward (full := SimpleGraph.IsVertexTransitive.fractionalChromaticNumber_eq)}`IsVertexTransitive.fractionalChromaticNumber_eq`).
-/

public section

open Finset
open scoped Pointwise

namespace SimpleGraph

variable {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Finset V → ℝ}

/-- *Summing the covering constraints.* For a fractional colouring {lean}`w` of a graph on $`n`
vertices with independence number $`\alpha`, $`n \le \alpha \Sigma_s w s`: every vertex is covered
with weight at least $`1`, and every set of nonzero weight is a coclique, with at most $`\alpha`
vertices. -/
theorem IsFractionalColoring.card_le_indepNum_mul_sum (hw : G.IsFractionalColoring w) :
    (Fintype.card V : ℝ) ≤ G.indepNum * ∑ s, w s := by
  have hcover := (isFractionalColoring_iff_isFractionalCover.1 hw).1
  have hunion : (univ : Finset (Finset V)).biUnion id = univ :=
    eq_univ_of_forall fun x ↦ mem_biUnion.2 ⟨{x}, mem_univ _, mem_singleton_self x⟩
  calc
    (Fintype.card V : ℝ) ≤ ∑ s : Finset V, (#s : ℝ) * w s := by
      simpa [hunion] using hcover.sum_le_sum_mul (y := fun _ ↦ 1) (c := fun s ↦ (#s : ℝ))
        (fun _ _ ↦ zero_le_one) (fun _ ↦ by simp)
    _ ≤ ∑ s : Finset V, (G.indepNum : ℝ) * w s := by
      refine sum_le_sum fun s _ ↦ ?_
      rcases eq_or_ne (w s) 0 with hs | hs
      · simp [hs]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hw.isIndepSet hs).card_le_indepNum)
          (hw.nonneg s)
    _ = G.indepNum * ∑ s, w s := (mul_sum _ _ _).symm

/-- A proper colouring of {lean}`G` with colours in a finite type {lean}`α` gives
$`\chi_f(G) \le |\alpha|`: it is a homomorphism into the complete graph on {lean}`α`, whose
fractional chromatic number is at most $`|\alpha|` by the vertex-count bound. -/
theorem Coloring.fractionalChromaticNumber_le [Fintype α] (C : G.Coloring α) :
    G.fractionalChromaticNumber ≤ Fintype.card α := by
  classical
  exact (fractionalChromaticNumber_mono_of_hom C).trans (fractionalChromaticNumber_le_card _)

/-- A graph colourable with {lean}`k` colours has fractional chromatic number at most {lean}`k`. -/
theorem Colorable.fractionalChromaticNumber_le {k : ℕ} (h : G.Colorable k) :
    G.fractionalChromaticNumber ≤ k := by
  simpa using h.some.fractionalChromaticNumber_le

variable (G) in
/-- *$`n / \alpha \le \chi_f \le \chi`.* For a graph on $`n` vertices with independence number
$`\alpha` and chromatic number $`\chi`, the fractional chromatic number lies between $`n / \alpha`
and $`\chi`. On the empty vertex type all three are $`0` (with $`n / \alpha = 0 / 0 = 0`). -/
theorem card_div_indepNum_le_fractionalChromaticNumber :
    (Fintype.card V : ℝ) / G.indepNum ≤ G.fractionalChromaticNumber ∧
      G.fractionalChromaticNumber ≤ G.chromaticNumber.toNat := by
  refine ⟨le_fractionalChromaticNumber fun w hw ↦ ?_, ?_⟩
  · rcases (Nat.zero_le G.indepNum).eq_or_lt with hα | hα
    · simpa [← hα] using hw.sum_nonneg
    · rw [div_le_iff₀' (by exact_mod_cast hα)]
      exact hw.card_le_indepNum_mul_sum
  · obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    exact Colorable.fractionalChromaticNumber_le ⟨C⟩

/-- *$`\chi_f = n / \alpha` for finite vertex-transitive graphs.* This includes the empty graph,
with the convention $`0 / 0 = 0`. -/
theorem IsVertexTransitive.fractionalChromaticNumber_eq (hG : G.IsVertexTransitive) :
    G.fractionalChromaticNumber = Fintype.card V / G.indepNum := by
  refine le_antisymm ?_ (card_div_indepNum_le_fractionalChromaticNumber G).1
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [fractionalChromaticNumber_eq_zero_of_isEmpty]
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  have : MulAction.IsPretransitive (G ≃g G) V := isVertexTransitive_iff_isPretransitive.1 hG
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  have hα : (0 : ℝ) < G.indepNum := Nat.cast_pos.2 G.indepNum_pos
  have hN : (0 : ℝ) < Fintype.card (G ≃g G) := by exact_mod_cast Fintype.card_pos
  set c : ℝ := Fintype.card V / (G.indepNum * Fintype.card (G ≃g G)) with hc
  have hindep (g : G ≃g G) : G.IsIndepSet ((g⁻¹ • T : Finset V) : Set V) := by
    rw [Finset.coe_smul_finset, ← Set.preimage_smul]
    simpa only [SimpleGraph.Embedding.coe_toHom, RelIso.coe_toRelEmbedding, RelIso.smul_def]
      using g.toHom.isIndepSet_preimage hT.isIndepSet
  have hcover (x : V) : 1 ≤ ∑ g : G ≃g G with x ∈ g⁻¹ • T, c := by
    have hcount := Finset.card_mul_card_filter_smul_mem (G := G ≃g G) T x
    rw [hT.card_eq] at hcount
    have hcount' : (Fintype.card V : ℝ) * #{g : G ≃g G | x ∈ g⁻¹ • T} =
        Fintype.card (G ≃g G) * G.indepNum := by
      simp only [Finset.mem_inv_smul_finset_iff]
      exact_mod_cast hcount
    rw [sum_const, nsmul_eq_mul, hc]
    refine le_of_eq ?_
    rw [← mul_div_assoc, eq_div_iff (mul_pos hα hN).ne']
    nlinarith [hcount']
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (G := G)
    (fun g : G ≃g G ↦ g⁻¹ • T) (fun _ ↦ c) (fun _ ↦ by positivity) (fun g _ ↦ hindep g) hcover
  refine (fractionalChromaticNumber_le_sum hw).trans_eq ?_
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp

end SimpleGraph
