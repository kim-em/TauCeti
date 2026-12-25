/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Subspace embeddings and sketch-and-solve

A $`k \times d` real matrix $`S` is an $`\varepsilon`-subspace embedding of a subspace $`V` of
$`\mathbb{R}^d` when it multiplies the squared Euclidean norm of every vector of $`V` by a factor in
$`[1 - \varepsilon, 1 + \varepsilon]`:
$`(1 - \varepsilon) \|y\|^2 \le \|Sy\|^2 \le (1 + \varepsilon) \|y\|^2` for $`y \in V`. This is the
property of a sketching matrix that makes a least-squares problem solvable on the sketched data: if
$`S` is an $`\varepsilon`-subspace embedding, with $`\varepsilon < 1`, of the span of the columns of
$`A` and of $`b`, then every minimiser of the sketched residual $`\|S(Ax - b)\|^2` over a set $`C`
is, up to the factor $`(1 + \varepsilon) / (1 - \varepsilon)`, a minimiser of the true residual
$`\|Ax - b\|^2` over $`C`.

## Main definitions

* {forward_lean}`Matrix.IsSubspaceEmbedding S V ε`: the matrix $`S` is an $`\varepsilon`-subspace
  embedding of the subspace $`V`.

## Main results

* {forward}`Matrix.isSubspaceEmbedding_iff_abs_sub_le`: the two-sided bound is the bound
  $`\left|\|Sy\|^2 - \|y\|^2\right| \le \varepsilon \|y\|^2` on the distortion of each squared norm.
* {forward}`Matrix.isSubspaceEmbedding_of_transpose_mul_self_eq_one`: a matrix with orthonormal
  columns is an $`\varepsilon`-subspace embedding of every subspace for every $`\varepsilon \ge 0`.
* {forward}`Matrix.isSubspaceEmbedding_zero_iff`: the zero matrix is an $`\varepsilon`-subspace
  embedding of $`V` exactly when $`V = \bot` or $`1 \le \varepsilon`.
* {forward}`Matrix.IsSubspaceEmbedding.dotProduct_self_le_of_mulVec_le`: for $`\varepsilon < 1`, if
  $`u` and $`v` lie in $`V` and $`\|Su\|^2 \le \|Sv\|^2`, then
  $`\|u\|^2 \le ((1 + \varepsilon) / (1 - \varepsilon)) \|v\|^2`.
* {forward}`Matrix.IsSubspaceEmbedding.sketch_and_solve`: if $`S` is an $`\varepsilon`-subspace
  embedding, $`\varepsilon < 1`, of the span of the columns of $`A` and of $`b`, and $`x_0`
  minimises $`\|S(Ax - b)\|^2` over a set $`C`, then
  $`\|Ax_0 - b\|^2 \le ((1 + \varepsilon) / (1 - \varepsilon)) \|Ax - b\|^2` for every $`x \in C`.

Squared Euclidean norms are written $`y \cdot y`, as dot products, so that no norm on
$`n \to \mathbb{R}` is involved; the sup norm that Mathlib puts on $`n \to \mathbb{R}` is never
used. The bound of sketch-and-solve is on squared residuals; it does not ask $`x_0` to lie in $`C`.

## References

* D. P. Woodruff, _Sketching as a Tool for Numerical Linear Algebra_, Foundations and Trends in
  Theoretical Computer Science 10 (2014), 1–157: Definition 1 (p. 10) for subspace embeddings of the
  column space of a matrix, and the proof of Theorem 21 and Corollary 22 (p. 32) for
  sketch-and-solve regression, unconstrained and constrained. There the conclusion is stated with
  the factor $`1 + \varepsilon` on norms, after rescaling $`\varepsilon`; the factor
  $`(1 + \varepsilon) / (1 - \varepsilon)` on squared norms proved here is the one the argument
  gives without rescaling.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n p : Type*} [Fintype m] [Fintype n]

/-- The real matrix {lean}`S` is an {lean}`ε`-subspace embedding of the subspace {lean}`V` when it
multiplies the squared Euclidean norm of every vector of {lean}`V` by a factor in
$`[1 - \varepsilon, 1 + \varepsilon]`:
$`(1 - \varepsilon) \|y\|^2 \le \|Sy\|^2 \le (1 + \varepsilon) \|y\|^2` for every $`y \in V`.
-/
def IsSubspaceEmbedding (S : Matrix m n ℝ) (V : Submodule ℝ (n → ℝ)) (ε : ℝ) : Prop :=
  ∀ y ∈ V, (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ∧ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y)

variable {S : Matrix m n ℝ} {V W : Submodule ℝ (n → ℝ)} {ε δ : ℝ}

/-- Unfolding lemma for {name}`Matrix.IsSubspaceEmbedding`. -/
theorem isSubspaceEmbedding_iff :
    S.IsSubspaceEmbedding V ε ↔ ∀ y ∈ V, (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ∧
      (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y) :=
  Iff.rfl

/-- A matrix is an {lean}`ε`-subspace embedding of {lean}`V` exactly when it changes the squared
norm of every vector $`y` of {lean}`V` by at most $`\varepsilon \|y\|^2`. -/
theorem isSubspaceEmbedding_iff_abs_sub_le :
    S.IsSubspaceEmbedding V ε ↔ ∀ y ∈ V, |(S *ᵥ y) ⬝ᵥ (S *ᵥ y) - y ⬝ᵥ y| ≤ ε * (y ⬝ᵥ y) := by
  refine forall₂_congr fun y _ ↦ ?_
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

namespace IsSubspaceEmbedding

/-- The lower bound of a subspace embedding: $`(1 - \varepsilon) \|y\|^2 \le \|Sy\|^2` for
$`y \in V`. -/
theorem one_sub_mul_le (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    (1 - ε) * (y ⬝ᵥ y) ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) :=
  (h y hy).1

/-- The upper bound of a subspace embedding: $`\|Sy\|^2 \le (1 + \varepsilon) \|y\|^2` for
$`y \in V`. -/
theorem le_one_add_mul (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    (S *ᵥ y) ⬝ᵥ (S *ᵥ y) ≤ (1 + ε) * (y ⬝ᵥ y) :=
  (h y hy).2

/-- A subspace embedding changes the squared norm of $`y \in V` by at most $`\varepsilon \|y\|^2`.
-/
theorem abs_sub_le (h : S.IsSubspaceEmbedding V ε) {y : n → ℝ} (hy : y ∈ V) :
    |(S *ᵥ y) ⬝ᵥ (S *ᵥ y) - y ⬝ᵥ y| ≤ ε * (y ⬝ᵥ y) :=
  isSubspaceEmbedding_iff_abs_sub_le.1 h y hy

/-- An {lean}`ε`-subspace embedding of {lean}`V` is a {lean}`δ`-subspace embedding of every smaller
subspace {lean}`W` for every $`\delta \ge \varepsilon`. -/
theorem mono (h : S.IsSubspaceEmbedding V ε) (hWV : W ≤ V) (hεδ : ε ≤ δ) :
    S.IsSubspaceEmbedding W δ := fun y hy ↦ by
  have := dotProduct_self_nonneg y
  have h₁ := h.one_sub_mul_le (hWV hy)
  have h₂ := h.le_one_add_mul (hWV hy)
  constructor <;> nlinarith

/-- *Sketched comparison.* For $`\varepsilon < 1`, an {lean}`ε`-subspace embedding of {lean}`V`
compares squared norms of vectors of {lean}`V` up to the factor
$`(1 + \varepsilon) / (1 - \varepsilon)`: if $`u, v \in V` and $`\|Su\|^2 \le \|Sv\|^2`, then
$`\|u\|^2 \le ((1 + \varepsilon) / (1 - \varepsilon)) \|v\|^2`. -/
theorem dotProduct_self_le_of_mulVec_le (h : S.IsSubspaceEmbedding V ε) (hε : ε < 1)
    {u v : n → ℝ} (hu : u ∈ V) (hv : v ∈ V)
    (huv : (S *ᵥ u) ⬝ᵥ (S *ᵥ u) ≤ (S *ᵥ v) ⬝ᵥ (S *ᵥ v)) :
    u ⬝ᵥ u ≤ (1 + ε) / (1 - ε) * (v ⬝ᵥ v) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hε)]
  linarith [h.one_sub_mul_le hu, h.le_one_add_mul hv]

/-- *Sketch-and-solve.* Let {lean}`A` be an $`n \times p` real matrix, $`b \in \mathbb{R}^n` and
{lean}`C` a set of vectors of $`\mathbb{R}^p`. If {lean}`S` is an {lean}`ε`-subspace embedding, with
$`\varepsilon < 1`, of the span of the columns of {lean}`A` and of {lean}`b`, and {lean}`x₀`
minimises the sketched squared residual $`\|S(Ax - b)\|^2` over {lean}`C`, then
$`\|Ax_0 - b\|^2 \le ((1 + \varepsilon) / (1 - \varepsilon)) \|Ax - b\|^2` for every $`x \in C`. The
vector {lean}`x₀` need not lie in {lean}`C`; when it does, it minimises the squared residual
$`\|Ax - b\|^2` over {lean}`C` up to the factor $`(1 + \varepsilon) / (1 - \varepsilon)`. -/
theorem sketch_and_solve [Fintype p] {A : Matrix n p ℝ} {b : n → ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b}) ε)
    (hε : ε < 1) {C : Set (p → ℝ)} {x₀ : p → ℝ}
    (hmin : IsMinOn (fun x ↦ (S *ᵥ (A *ᵥ x - b)) ⬝ᵥ (S *ᵥ (A *ᵥ x - b))) C x₀) :
    ∀ x ∈ C, (A *ᵥ x₀ - b) ⬝ᵥ (A *ᵥ x₀ - b) ≤
      (1 + ε) / (1 - ε) * ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) := by
  have hmem (x : p → ℝ) : A *ᵥ x - b ∈ LinearMap.range A.mulVecLin ⊔ Submodule.span ℝ {b} :=
    Submodule.sub_mem_sup ⟨x, A.mulVecLin_apply x⟩ (Submodule.mem_span_singleton_self b)
  exact fun x hx ↦
    hS.dotProduct_self_le_of_mulVec_le hε (hmem x₀) (hmem x) (isMinOn_iff.1 hmin x hx)

end IsSubspaceEmbedding

@[simp]
theorem isSubspaceEmbedding_bot : S.IsSubspaceEmbedding ⊥ ε := fun y hy ↦ by
  rw [Submodule.mem_bot] at hy
  simp [hy]

/-- A matrix with orthonormal columns, $`S^T S = 1`, preserves every squared norm, so it is an
{lean}`ε`-subspace embedding of every subspace for every $`\varepsilon \ge 0`. -/
theorem isSubspaceEmbedding_of_transpose_mul_self_eq_one [DecidableEq n] (hS : Sᵀ * S = 1)
    (hε : 0 ≤ ε) (V : Submodule ℝ (n → ℝ)) : S.IsSubspaceEmbedding V ε := fun y _ ↦ by
  have hy : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ y := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hS, one_mulVec]
  have := dotProduct_self_nonneg y
  constructor <;> nlinarith

/-- The identity matrix is an {lean}`ε`-subspace embedding of every subspace for every
$`\varepsilon \ge 0`. -/
theorem isSubspaceEmbedding_one [DecidableEq n] (hε : 0 ≤ ε) (V : Submodule ℝ (n → ℝ)) :
    (1 : Matrix n n ℝ).IsSubspaceEmbedding V ε :=
  isSubspaceEmbedding_of_transpose_mul_self_eq_one (by simp) hε V

/-- The zero matrix is an {lean}`ε`-subspace embedding of {lean}`V` exactly when {lean}`V` is the
zero subspace or $`\varepsilon \ge 1`. -/
@[simp]
theorem isSubspaceEmbedding_zero_iff :
    (0 : Matrix m n ℝ).IsSubspaceEmbedding V ε ↔ V = ⊥ ∨ 1 ≤ ε := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hV ↦ ?_, ?_⟩
  · obtain ⟨y, hyV, hy⟩ := (Submodule.ne_bot_iff V).1 hV
    have hpos : 0 < y ⬝ᵥ y := dotProduct_self_pos_iff.2 hy
    have := h.one_sub_mul_le hyV
    rw [zero_mulVec, dotProduct_zero] at this
    nlinarith
  · rintro (rfl | hε)
    · exact isSubspaceEmbedding_bot
    · intro y _
      have := dotProduct_self_nonneg y
      rw [zero_mulVec, dotProduct_zero]
      constructor <;> nlinarith

end Matrix
