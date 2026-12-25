/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Chain
public import TauCeti.LinearAlgebra.RootSystem.AdjoinPendant
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine diagrams $`\tilde{B}_l` and $`A^{(2)}_{2l-1}` are not of finite type

A connected finite-type diagram is a tree of maximal degree three, and the constraints of the
Cartan-Killing classification that remain concern where a branch vertex and a multiple edge may sit.
The fork bound
({name (scope := "TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic")}`TauCeti.eq_zero_or_eq_one_one_or_eq_one_two_le_four_of_isFiniteType_star_three`)
settles the simply-laced branchings; the rank-two estimates of
{module}`TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic` settle a multiple edge locally; and
{name}`TauCeti.IsFiniteType.apply_mul_apply_eq_one_of_three_le_card` already excludes a multiple
edge _incident to_ a branch vertex, since a vertex of degree three meets each of its neighbours
along a single edge. What none of them reaches is a double edge at a positive distance from a branch
vertex, and the list $`A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2` has no such member. This file
supplies that step.

The obstruction is the extended Dynkin diagram $`\tilde{B}_l`, which is exactly the diagram of
$`B_l` with one further vertex joined to the second vertex of its chain: a fork at one end, a chain,
and the double edge of $`B_l` at the other end. Adjoining a pendant vertex is the general operation
{name}`TauCeti.adjoinPendant`, and {forward_lean}`TauCeti.affineBCartanMatrix n` is $`B_{n+3}` with
a pendant vertex adjoined at the index $`1`, so that the number of vertices separating the fork from
the double edge is arbitrary. An acyclic diagram whose only multiple edge is a double edge, and
which has a branch vertex, carries one of these or one of their transposes: keep the path joining
the branch vertex to the double edge, two further neighbours of the branch vertex, and nothing else.
Carrying that extraction out is left to the step that assembles the classification; what this file
provides is the exclusion it needs, in the form {name}`TauCeti.IsFiniteType.submatrix` consumes.

The certificate is the vector of *comarks* {forward}`TauCeti.affineBComark`: the value $`1` at the
two vertices of the fork and at the short vertex beyond the double edge, and $`2` at every vertex in
between. The Cartan matrix annihilates them, so they are a nonzero subdominant vector and
{name}`TauCeti.IsFiniteType.eq_zero_of_forall_mul_sum_apply_mul_nonpos` excludes the diagram. The
transposed family, $`C_{n+3}` with the same pendant vertex adjoined, is the twisted affine diagram
$`A^{(2)}_{2l-1}`, and it is excluded through {name}`TauCeti.IsFiniteType.transpose`. The rows of
the chain are evaluated with {name}`TauCeti.sum_range_chainBEntry_mul`. Its simply-laced
specialization is {name}`TauCeti.sum_range_chainEntry_mul`, used by
{module -checked}`TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic`.

The exclusion is sharp in the only direction available to it: deleting the pendant vertex leaves
{forward_lean}`CartanMatrix.B (n + 3)`, which
{name (scope := "TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical")}`TauCeti.isFiniteType_cartanMatrix_B`
proves to be of finite type, so it is the fork, and not the double edge, that these diagrams die of.

## Main definitions

* {forward}`TauCeti.affineBCartanMatrix`: the Cartan matrix of the extended Dynkin diagram
  $`\tilde{B}_l`, for $`\mathcal{l} = n + 3`.
* {forward}`TauCeti.affineBComark`: its comarks, the test vector the exclusion is proved with.

## Main results

* {forward}`TauCeti.sum_affineBCartanMatrix_mul_affineBComark_eq_zero`: the comarks are a null
  vector of the Cartan matrix.
* {forward}`TauCeti.not_isFiniteType_affineBCartanMatrix` and
  {forward}`TauCeti.not_isFiniteType_affineBCartanMatrix_transpose`:
  {forward_lean (ns := TauCeti)}`affineBCartanMatrix n` and its transpose, the affine diagrams
  $`\tilde{B}_l` and $`A^{(2)}_{2l-1}`, are not of finite type.

## References

This file continues the chain and fork length constraints of the classification of finite-type
Cartan matrices. The diagram is the affine type $`B^{(1)}_l` of V. G. Kac, *Infinite Dimensional Lie
Algebras*, 3rd ed., Ch. 4 and Table Aff 1. Kac writes
$`a_{ij} = \langle \alpha_j, \alpha_i^\vee \rangle`, the transpose of the convention
$`\operatorname{cartanMatrix}(i, j) = \langle \alpha_i, \alpha_j^\vee \rangle` used here, so the
null vector below is his vector of comarks. See also J. E. Humphreys, _Introduction to Lie Algebras
and Representation Theory_, §11.4, where the same configuration is excluded.
-/

public section

open scoped Matrix

namespace TauCeti

/-! ### The affine diagram $`\tilde{B}_l` -/

/-- *The Cartan matrix of the extended Dynkin diagram $`\tilde{B}_l`*, for $`\mathcal{l} = n + 3`:
the chain of $`B_l`, whose last edge is double, with one further vertex joined to its second vertex.
That second vertex is then joined to three others, and the double edge stands at the far end of the
chain, at an arbitrary distance from it - at $`n = 0` the branch vertex carries the double edge
itself. -/
def affineBCartanMatrix (n : ℕ) :
    Matrix (Option (Fin (n + 3))) (Option (Fin (n + 3))) ℤ :=
  adjoinPendant (CartanMatrix.B (n + 3)) ⟨1, by omega⟩

/-- $`\tilde{B}_l` as a pendant vertex adjoined to $`B_l`. This is not a {tactic}`simp` lemma: it
would dismantle the left-hand sides of the entry lemmas below, which state the entries of
$`\tilde{B}_l` in its own terms. It is what identifies a diagram extracted from a larger one with
this family, together with the entry lemmas. -/
lemma affineBCartanMatrix_def (n : ℕ) :
    affineBCartanMatrix n = adjoinPendant (CartanMatrix.B (n + 3)) ⟨1, by omega⟩ := (rfl)

/-- The pendant vertex of $`\tilde{B}_l` is joined to the vertex $`1` of the chain alone. -/
@[simp] lemma affineBCartanMatrix_none_some (n : ℕ) (j : Fin (n + 3)) :
    affineBCartanMatrix n none (some j) = if (j : ℕ) = 1 then -1 else 0 := by
  rw [affineBCartanMatrix_def, adjoinPendant_none_some]
  simp [Fin.ext_iff]

/-- The pendant vertex of $`\tilde{B}_l` is joined to the vertex $`1` of the chain alone. -/
@[simp] lemma affineBCartanMatrix_some_none (n : ℕ) (j : Fin (n + 3)) :
    affineBCartanMatrix n (some j) none = if (j : ℕ) = 1 then -1 else 0 := by
  rw [affineBCartanMatrix_def, adjoinPendant_some_none]
  simp [Fin.ext_iff]

/-- Adjoining the pendant vertex changes no entry of the chain of $`B_l`. -/
@[simp] lemma affineBCartanMatrix_some_some (n : ℕ) (j k : Fin (n + 3)) :
    affineBCartanMatrix n (some j) (some k) = CartanMatrix.B (n + 3) j k := by
  rw [affineBCartanMatrix_def, adjoinPendant_some_some]

/-- Deleting the pendant vertex of $`\tilde{B}_l` leaves $`B_l`, which is of finite type. -/
@[simp] lemma affineBCartanMatrix_submatrix_some (n : ℕ) :
    (affineBCartanMatrix n).submatrix some some = CartanMatrix.B (n + 3) := by
  rw [affineBCartanMatrix_def, adjoinPendant_submatrix_some]

/-- *Reversing the double edge of $`\tilde{B}_l` gives $`C_l` with the same pendant vertex*, the
twisted affine diagram $`A^{(2)}_{2l-1}`. -/
@[simp] lemma affineBCartanMatrix_transpose (n : ℕ) :
    (affineBCartanMatrix n)ᵀ = adjoinPendant (CartanMatrix.C (n + 3)) ⟨1, by omega⟩ := by
  rw [affineBCartanMatrix_def, adjoinPendant_transpose, CartanMatrix.B_transpose]

/-- $`\tilde{B}_l` is a generalized Cartan matrix: its diagonal is $`2`. -/
@[simp] lemma affineBCartanMatrix_diag (n : ℕ) (v : Option (Fin (n + 3))) :
    affineBCartanMatrix n v v = 2 := by
  rw [affineBCartanMatrix_def]
  exact adjoinPendant_diag (fun j ↦ CartanMatrix.B_diag (n + 3) j) v

/-- $`\tilde{B}_l` is a generalized Cartan matrix: its off-diagonal entries are nonpositive. -/
lemma affineBCartanMatrix_apply_le_zero_of_ne (n : ℕ) {v w : Option (Fin (n + 3))} (hvw : v ≠ w) :
    affineBCartanMatrix n v w ≤ 0 := by
  rw [affineBCartanMatrix_def]
  exact adjoinPendant_apply_le_zero_of_ne
    (fun j k hjk ↦ CartanMatrix.B_off_diag_nonpos (n + 3) j k hjk) hvw

/-! ### The rows of $`\tilde{B}_l` at its comarks -/

/-- The *comarks* of $`\tilde{B}_l`: the value $`1` at the two vertices of the fork and at the short
vertex beyond the double edge, and $`2` at every vertex of the chain in between.

Along the chain these are the coefficients of the highest root of $`B_l` in the basis of simple
coroots,
$`\theta^\vee = \alpha_1^\vee + 2 \alpha_2^\vee + \cdots + 2 \alpha_{\ell-1}^\vee + \alpha_\ell^\vee`,
and the pendant vertex carries $`1`: they are the comarks of the affine type $`B^{(1)}_l`, which is
what a null vector of the Cartan matrix is in the convention
$`\operatorname{cartanMatrix}(i, j) = \langle \alpha_i, \alpha_j^\vee \rangle` used here. -/
def affineBComark (n : ℕ) : Option (Fin (n + 3)) → ℚ
  | none => 1
  | some j => if (j : ℕ) = 0 ∨ (j : ℕ) = n + 2 then 1 else 2

@[simp] lemma affineBComark_none (n : ℕ) : affineBComark n none = 1 := (rfl)

@[simp] lemma affineBComark_some (n : ℕ) (j : Fin (n + 3)) :
    affineBComark n (some j) = if (j : ℕ) = 0 ∨ (j : ℕ) = n + 2 then 1 else 2 := (rfl)

/-- The comarks are positive; in particular they are not the zero vector. -/
lemma affineBComark_pos (n : ℕ) (v : Option (Fin (n + 3))) : 0 < affineBComark n v := by
  cases v with
  | none => rw [affineBComark_none]; norm_num
  | some j => rw [affineBComark_some]; split_ifs <;> norm_num

/-- The chain of $`\tilde{B}_l` weighted by the comarks: its row {lean}`a` sums to $`1` at the
branch vertex, where the pendant edge will contribute the missing $`-1`, and to $`0` at every other
vertex. -/
private theorem sum_range_chainBEntry_mul_affineBComark (n : ℕ) {a : ℕ} (ha : a < n + 3) :
    ∑ s ∈ Finset.range (n + 3),
        (chainBEntry (n + 2) a s : ℚ) * (if s = 0 ∨ s = n + 2 then 1 else 2)
      = if a = 1 then 1 else 0 := by
  rw [sum_range_chainBEntry_mul ha]
  match a with
  | 0 => split_ifs <;> grind
  | 1 => split_ifs <;> grind
  | k + 2 => split_ifs <;> grind

/-- The chain row of $`\tilde{B}_l` at a chain vertex, before the pendant edge is added. -/
private theorem sum_cartanMatrix_B_mul_affineBComark (n : ℕ) (j : Fin (n + 3)) :
    ∑ k : Fin (n + 3), (CartanMatrix.B (n + 3) j k : ℚ) * affineBComark n (some k)
      = if (j : ℕ) = 1 then 1 else 0 := by
  have hcast : ∀ k : Fin (n + 3), ((CartanMatrix.B (n + 3) j k : ℤ) : ℚ) * affineBComark n (some k)
      = (chainBEntry (n + 2) (j : ℕ) (k : ℕ) : ℚ)
        * (if (k : ℕ) = 0 ∨ (k : ℕ) = n + 2 then 1 else 2) := by
    intro k
    rw [← chainBEntry_eq_cartanMatrix_B, affineBComark_some]
    norm_num
  rw [Finset.sum_congr rfl fun k _ ↦ hcast k,
    Fin.sum_univ_eq_sum_range
      (fun s ↦ (chainBEntry (n + 2) (j : ℕ) s : ℚ) * (if s = 0 ∨ s = n + 2 then 1 else 2)) (n + 3)]
  exact sum_range_chainBEntry_mul_affineBComark n j.isLt

/-- *The row of $`\tilde{B}_l` at the pendant vertex annihilates the comarks*: that vertex carries
the comark $`1`, and its single neighbour, the branch vertex, carries the comark $`2`.

This row and its companion below are the two halves of
{forward}`TauCeti.sum_affineBCartanMatrix_mul_affineBComark_eq_zero`, which states them uniformly
and is the form a consumer wants; they are private. -/
private theorem sum_affineBCartanMatrix_mul_affineBComark_none_eq_zero (n : ℕ) :
    ∑ w, (affineBCartanMatrix n none w : ℚ) * affineBComark n w = 0 := by
  rw [Fintype.sum_option]
  have hchain : ∀ k : Fin (n + 3),
      ((affineBCartanMatrix n none (some k) : ℤ) : ℚ) * affineBComark n (some k)
        = if k = (⟨1, by omega⟩ : Fin (n + 3)) then -2 else 0 := by
    intro k
    have hk : (k = (⟨1, by omega⟩ : Fin (n + 3))) ↔ ((k : ℕ) = 1) := Fin.ext_iff
    rw [affineBCartanMatrix_none_some, affineBComark_some]
    simp only [hk]
    split_ifs <;> grind
  rw [Finset.sum_congr rfl fun k _ ↦ hchain k,
    Finset.sum_ite_eq' Finset.univ (⟨1, by omega⟩ : Fin (n + 3)) fun _ ↦ (-2 : ℚ),
    ite_eq_left (Finset.mem_univ _), affineBCartanMatrix_diag, affineBComark_none]
  norm_num

/-- *The rows of $`\tilde{B}_l` at a chain vertex annihilate the comarks.* Away from the branch
vertex the chain of $`B_l` does it alone; at the branch vertex the chain leaves $`1`, which the
pendant edge cancels.

Private, for the reason given at
{name}`TauCeti.sum_affineBCartanMatrix_mul_affineBComark_none_eq_zero`. -/
private theorem sum_affineBCartanMatrix_mul_affineBComark_some_eq_zero (n : ℕ) (j : Fin (n + 3)) :
    ∑ w, (affineBCartanMatrix n (some j) w : ℚ) * affineBComark n w = 0 := by
  rw [Fintype.sum_option, affineBCartanMatrix_some_none, affineBComark_none]
  have hchain : ∀ k : Fin (n + 3),
      ((affineBCartanMatrix n (some j) (some k) : ℤ) : ℚ) * affineBComark n (some k)
        = ((CartanMatrix.B (n + 3) j k : ℤ) : ℚ) * affineBComark n (some k) := by
    intro k
    rw [affineBCartanMatrix_some_some]
  rw [Finset.sum_congr rfl fun k _ ↦ hchain k, sum_cartanMatrix_B_mul_affineBComark]
  split_ifs <;> grind

/-- *The comarks of $`\tilde{B}_l` are a null vector of its Cartan matrix.* This is the certificate
the exclusion runs on, stated in the shape
{name}`TauCeti.IsFiniteType.eq_zero_of_forall_mul_sum_apply_mul_nonpos` consumes.

This is not a {tactic}`simp` lemma: {name}`Fintype.sum_option` and the entry lemmas above dismantle
the left-hand side before the equation could fire, so the attribute would report only as a
{name}`Batteries.Linter.simpNF` violation. -/
theorem sum_affineBCartanMatrix_mul_affineBComark_eq_zero (n : ℕ) (v : Option (Fin (n + 3))) :
    ∑ w, (affineBCartanMatrix n v w : ℚ) * affineBComark n w = 0 := by
  cases v with
  | none => exact sum_affineBCartanMatrix_mul_affineBComark_none_eq_zero n
  | some j => exact sum_affineBCartanMatrix_mul_affineBComark_some_eq_zero n j

/-- *The affine diagram $`\tilde{B}_l` is not of finite type.* It is $`B_l` with one further vertex
adjoined to the second vertex of its chain, so a fork joined by a chain to a double edge; its
comarks are a nonzero subdominant vector, indeed a null vector, so
{name}`TauCeti.IsFiniteType.eq_zero_of_forall_mul_sum_apply_mul_nonpos` excludes it.

For $`n \ge 1` no earlier elimination reaches it: it is a genuine generalized Cartan matrix, its
branch vertex has degree three, its one double edge is the only multiple edge and has Cartan product
$`2`, which the rank-two estimates allow, and the fork bound applies to simply-laced stars only. At
$`n = 0` the branch vertex carries the double edge itself, and
{name}`TauCeti.IsFiniteType.apply_mul_apply_eq_one_of_three_le_card` - a branch vertex is simply
laced - already excludes that member. -/
theorem not_isFiniteType_affineBCartanMatrix (n : ℕ) :
    ¬ IsFiniteType (affineBCartanMatrix n) := by
  intro h
  have hzero := h.eq_zero_of_forall_mul_sum_apply_mul_nonpos (x := affineBComark n) fun v ↦ by
    rw [sum_affineBCartanMatrix_mul_affineBComark_eq_zero]
    norm_num
  exact absurd (congrFun hzero none) (affineBComark_pos n none).ne'

/-- *The same diagram with its double edge reversed is not of finite type either.* Transposing
$`\tilde{B}_l` reverses every edge, so it fixes the pendant edge and the chain and turns the double
edge of $`B_l` into that of $`C_l`, giving the twisted affine diagram $`A^{(2)}_{2l-1}`. The two
orientations are the two ways a double edge can face a branch vertex, so together with
{name}`TauCeti.not_isFiniteType_affineBCartanMatrix` this rules out both. -/
theorem not_isFiniteType_affineBCartanMatrix_transpose (n : ℕ) :
    ¬ IsFiniteType (affineBCartanMatrix n)ᵀ := by
  intro h
  refine not_isFiniteType_affineBCartanMatrix n ?_
  rw [← Matrix.transpose_transpose (affineBCartanMatrix n)]
  exact h.transpose

end TauCeti
