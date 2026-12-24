/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Duality

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The three forms of the Lovász theta function agree

The Lovász theta function {name}`SimpleGraph.lovaszTheta` of $`G` is defined by its semidefinite
form: the largest entry sum $`\sum_i \sum_j B_{ij}` of a positive semidefinite real matrix $`B` of
trace $`1` that vanishes on the edges of $`G`. This file proves that, on a nonempty vertex type,
$`\vartheta(G)` is also

* the least $`t` for which $`G` has an orthonormal representation in some $`\mathbb{R}^N`, that is
  unit vectors $`u_i` with $`\langle u_i, u_j \rangle = 0` for distinct nonadjacent $`i` and $`j`,
  together with a unit vector $`c` (a handle) such that $`1 \le t \cdot \langle c, u_i \rangle^2`
  for every vertex $`i`; and
* the least largest eigenvalue of a real symmetric matrix $`A` with $`A_{ij} = 1` whenever $`i` and
  $`j` are not adjacent (in particular on the diagonal),

and that both minima are attained. These are the descriptions of $`\vartheta` used to bound it from
above: an orthonormal representation or a matrix $`A` of the second kind certifies an upper bound
on $`\vartheta(G)`, while an admissible matrix $`B` certifies a lower bound.

The statements combine the comparisons of
{module}`TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Duality`, which are proved for an arbitrary
bound $`t`, with the attainment of the semidefinite form and its homogeneous version
{name}`SimpleGraph.sum_sum_le_lovaszTheta_mul_trace`.

## Main results

* {forward}`SimpleGraph.lovaszTheta_le_of_orthonormalRepresentation`,
  {forward}`SimpleGraph.lovaszTheta_le_of_posSemidef_smul_one_sub`,
  {forward}`SimpleGraph.lovaszTheta_le_eigenvalues₀`: upper bounds on $`\vartheta(G)` from an
  orthonormal representation with a handle, and from a matrix that is $`1` at the nonadjacent pairs.
* {forward}`SimpleGraph.exists_orthonormalRepresentation_lovaszTheta`,
  {forward}`SimpleGraph.exists_posSemidef_lovaszTheta_smul_one_sub`: both upper bounds are attained
  at $`\vartheta(G)` itself.
* {forward}`SimpleGraph.isLeast_orthonormalRepresentation`: the orthonormal representation form.
* {forward}`SimpleGraph.isLeast_eigenvalue`: the eigenvalue form.

## References

* D. E. Knuth, _The sandwich theorem_, Electron. J. Combin. 1 (1994), #A1, Theorem 12, (12.1).
* L. Lovász, _On the Shannon capacity of a graph_, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- *An orthonormal representation bounds $`\vartheta`.* Let $`u_i` be vectors of norm at most $`1`
with $`\langle u_i, u_j \rangle = 0` for distinct nonadjacent $`i` and $`j` (for unit vectors, an
orthonormal representation of {lean}`G`), and let {lean}`c` be a vector of norm at most $`1` with
$`1 \le t \cdot \langle c, u_i \rangle^2` for every vertex $`i`. Then $`\vartheta(G) \le t`. -/
theorem lovaszTheta_le_of_orthonormalRepresentation [Nonempty V] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) {u : V → E} {c : E}
    {t : ℝ} (hu : ∀ i, ‖u i‖ ≤ 1) (huG : ∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0)
    (hc : ‖c‖ ≤ 1) (ht : ∀ i, 1 ≤ t * ⟪c, u i⟫_ℝ ^ 2) :
    G.lovaszTheta ≤ t := by
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [hsum, htr] using
    G.sum_sum_le_mul_trace_of_orthonormalRepresentation hu huG hc ht hB hBG

/-- *A matrix that is $`1` at the nonadjacent pairs bounds $`\vartheta`.* If {lean}`A` is a real
matrix with $`A_{ij} = 1` whenever $`i` and $`j` are not adjacent and $`t \cdot 1 - A` is positive
semidefinite, then $`\vartheta(G) \le t`. -/
theorem lovaszTheta_le_of_posSemidef_smul_one_sub [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) {A : Matrix V V ℝ} {t : ℝ} (hAG : ∀ i j, ¬G.Adj i j → A i j = 1)
    (hA : (t • 1 - A).PosSemidef) : G.lovaszTheta ≤ t := by
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [hsum, htr] using G.sum_sum_le_mul_trace_of_posSemidef_smul_one_sub hAG hA hB hBG

/-- *The largest eigenvalue bounds $`\vartheta`.* If {lean}`A` is a real symmetric matrix with
$`A_{ij} = 1` whenever $`i` and $`j` are not adjacent, then $`\vartheta(G)` is at most the largest
eigenvalue of {lean}`A`. -/
theorem lovaszTheta_le_eigenvalues₀ [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hAG : ∀ i j, ¬G.Adj i j → A i j = 1) :
    G.lovaszTheta ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  G.lovaszTheta_le_of_posSemidef_smul_one_sub hAG
    ((hA.posSemidef_smul_one_sub_iff _).2 fun i ↦ hA.eigenvalues₀_antitone (Fin.zero_le i))

/-- *$`\vartheta` is attained by a matrix that is $`1` at the nonadjacent pairs.* Some real matrix
$`A` with $`A_{ij} = 1` whenever $`i` and $`j` are not adjacent has $`\vartheta(G) \cdot 1 - A`
positive semidefinite, so that every eigenvalue of $`A` is at most $`\vartheta(G)`. -/
theorem exists_posSemidef_lovaszTheta_smul_one_sub [DecidableEq V] (G : SimpleGraph V) :
    ∃ A : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → A i j = 1) ∧
      (G.lovaszTheta • 1 - A).PosSemidef :=
  G.exists_posSemidef_smul_one_sub_of_sum_sum_le fun _ hB hBG ↦
    sum_sum_le_lovaszTheta_mul_trace hB hBG

/-- *$`\vartheta` is attained by an orthonormal representation.* The graph {lean}`G` has an
orthonormal representation in some $`\mathbb{R}^N`, unit vectors $`u_i` with
$`\langle u_i, u_j \rangle = 0` for distinct nonadjacent $`i` and $`j`, together with a unit vector
$`c` such that $`\vartheta(G) \cdot \langle c, u_i \rangle^2 = 1` for every vertex $`i`. -/
theorem exists_orthonormalRepresentation_lovaszTheta (G : SimpleGraph V) :
    ∃ (N : ℕ) (u : V → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) ∧
      ∀ i, G.lovaszTheta * ⟪c, u i⟫_ℝ ^ 2 = 1 := by
  classical
  obtain ⟨A, hAG, hA⟩ := G.exists_posSemidef_lovaszTheta_smul_one_sub
  exact G.exists_orthonormalRepresentation_of_posSemidef_smul_one_sub hAG hA

/-- *The orthonormal representation form of the Lovász theta function.* On a nonempty vertex type,
$`\vartheta(G)` is the least real $`t` for which there are a dimension $`N`, unit vectors $`u_i` in
$`\mathbb{R}^N` with $`\langle u_i, u_j \rangle = 0` for distinct nonadjacent $`i` and $`j`, and a
unit vector $`c` with $`1 \le t \cdot \langle c, u_i \rangle^2` for every vertex $`i`; the minimum
is attained. -/
theorem isLeast_orthonormalRepresentation [Nonempty V] (G : SimpleGraph V) :
    IsLeast {t : ℝ | ∃ (N : ℕ) (u : V → EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin N)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) ∧
      ∀ i, 1 ≤ t * ⟪c, u i⟫_ℝ ^ 2} G.lovaszTheta := by
  refine ⟨?_, fun t ⟨N, u, c, hc, hu, huG, ht⟩ ↦
    G.lovaszTheta_le_of_orthonormalRepresentation (fun i ↦ (hu i).le) huG hc.le ht⟩
  obtain ⟨N, u, c, hc, hu, huG, ht⟩ := G.exists_orthonormalRepresentation_lovaszTheta
  exact ⟨N, u, c, hc, hu, huG, fun i ↦ (ht i).ge⟩

/-- *The eigenvalue form of the Lovász theta function.* On a nonempty vertex type, $`\vartheta(G)`
is the least largest eigenvalue of a real symmetric matrix $`A` with $`A_{ij} = 1` whenever $`i` and
$`j` are not adjacent (in particular on the diagonal); the minimum is attained. -/
theorem isLeast_eigenvalue [Nonempty V] [DecidableEq V] (G : SimpleGraph V) :
    IsLeast {t : ℝ | ∃ (A : Matrix V V ℝ) (hA : A.IsHermitian),
      (∀ i j, ¬G.Adj i j → A i j = 1) ∧ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = t}
      G.lovaszTheta := by
  refine ⟨?_, fun t ⟨A, hA, hAG, ht⟩ ↦ ht ▸ G.lovaszTheta_le_eigenvalues₀ hA hAG⟩
  obtain ⟨A, hAG, hA⟩ := G.exists_posSemidef_lovaszTheta_smul_one_sub
  -- `A` is symmetric, being the difference of the symmetric matrices `ϑ(G) • 1` and
  -- `ϑ(G) • 1 - A`.
  have hAh : A.IsHermitian := by
    simpa using (isHermitian_one.smul (IsSelfAdjoint.all G.lovaszTheta)).sub hA.isHermitian
  exact ⟨A, hAh, hAG, le_antisymm ((hAh.posSemidef_smul_one_sub_iff _).1 hA _)
    (G.lovaszTheta_le_eigenvalues₀ hAh hAG)⟩

end SimpleGraph
