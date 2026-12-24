/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplacian bounds on cuts

For a set $`S` of vertices of a finite simple graph $`G`, the quadratic form of the Laplacian $`L`
at the indicator vector $`𝟙_S` counts the edges leaving $`S`:
$`\mathbb{1}_S^{T} L \mathbb{1}_S = \#(\operatorname{interedges}(G, S, S^c))`
({name}`SimpleGraph.dotProduct_mulVec_lapMatrix_indicator`, in
{module}`TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm`). On $`n \ge 1` vertices the
vector $`𝟙_S - (|S|/n) 𝟙` is orthogonal to $`𝟙`, has the same quadratic form and squared norm
$`|S| (n - |S|) / n`; comparing its Rayleigh quotient with the algebraic connectivity $`\nu_{n-1}`
and the largest Laplacian eigenvalue $`\nu_1` gives
$`\nu_{n-1} |S| (n - |S|) / n \le \#(\operatorname{interedges}(G, S, S^c)) \le \nu_1 |S| (n - |S|) / n`.

## Main results

* {forward}`SimpleGraph.cut_bounds`: the number of edges leaving $`S` lies between
  $`\nu_{n-1} |S| (n - |S|) / n` and $`\nu_1 |S| (n - |S|) / n`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, _An Introduction to the Theory of Graph Spectra_,
  Cambridge University Press (2010), Theorem 7.5.1, p. 200.
* B. Mohar, _Graph Laplacians_, Chapter 4 of L. W. Beineke, R. J. Wilson (eds.), *Topics in
  Algebraic Graph Theory*, Cambridge University Press (2005), Lemma 4.1, p. 123.

The cut bounds and their proof are adapted from lean-ASGT, file ASGT/LaplacianSpectra/Bounds.lean
({forward (full := SimpleGraph.cut_bounds)}`cut_bounds`, stated there with the row sums
$`\sum_{x \in S} \#\{y \in S^c \mid \operatorname{Adj}_G(x, y)\}`).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- *Spectral bounds on cuts.* On a nonempty vertex type with $`n` vertices, for every set {lean}`S`
of vertices, the number of edges from {lean}`S` to its complement lies between
$`\nu_{n-1} |S| (n - |S|) / n` and $`\nu_1 |S| (n - |S|) / n`, where $`\nu_{n-1}` is the algebraic
connectivity and $`\nu_1` the largest Laplacian eigenvalue. -/
theorem cut_bounds [Nonempty V] (S : Finset V) :
    G.algebraicConnectivity * #S * (Fintype.card V - #S) / Fintype.card V ≤
      (#(G.interedges S Sᶜ) : ℝ) ∧
    (#(G.interedges S Sᶜ) : ℝ) ≤
      G.largestLapEigenvalue * #S * (Fintype.card V - #S) / Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set u : V → ℝ := (S : Set V).indicator 1 - (#S / n) • 1
  have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [n]
  have hu : ∑ x, u x = 0 := by
    have : ∑ x, u x = u ⬝ᵥ 1 := by simp [dotProduct]
    rw [this, sub_dotProduct, smul_dotProduct, indicator_one_dotProduct_one S, h11, smul_eq_mul,
      div_mul_cancel₀ _ hn.ne', sub_self]
  have huu : u ⬝ᵥ u = #S * (n - #S) / n := by
    simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      indicator_one_dotProduct_one S, indicator_one_dotProduct_self S, h11,
      dotProduct_comm (1 : V → ℝ) ((S : Set V).indicator 1), smul_eq_mul]
    field_simp
    ring
  -- `L 𝟙 = 0` and `L` is symmetric, so the quadratic form at `u` is the one at `𝟙_S`.
  have hL1 : G.lapMatrix ℝ *ᵥ 1 = 0 := G.lapMatrix_mulVec_one_eq_zero (R := ℝ)
  have hq : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = #(G.interedges S Sᶜ) := by
    rw [← G.dotProduct_mulVec_lapMatrix_indicator S]
    simp only [u, mulVec_sub, mulVec_smul, hL1, smul_zero, sub_zero, sub_dotProduct,
      smul_dotProduct, G.one_dotProduct_mulVec_lapMatrix, smul_zero, sub_zero]
  have hlo := G.algebraicConnectivity_mul_dotProduct_self_le hu
  have hhi := G.dotProduct_mulVec_lapMatrix_le u
  rw [hq, huu] at hlo hhi
  constructor
  · calc _ = G.algebraicConnectivity * (#S * (n - #S) / n) := by ring
      _ ≤ _ := hlo
  · calc _ ≤ G.largestLapEigenvalue * (#S * (n - #S) / n) := hhi
      _ = _ := by ring

end SimpleGraph
