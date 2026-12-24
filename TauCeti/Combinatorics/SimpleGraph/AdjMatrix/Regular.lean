/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.LagrangeProjection
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity and the all-ones matrix: Hoffman's polynomial

A finite graph is regular exactly when its adjacency matrix $`A` commutes with the all-ones matrix
$`J` ({name}`SimpleGraph.exists_isRegularOfDegree_iff_commute_adjMatrix`, in
{module}`TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic`). For a connected graph more is true: it
is regular exactly when $`J` is a polynomial in $`A` (Hoffman). If $`G` is connected and
$`k`-regular, the eigenspace of $`A` at $`k` is spanned by the all-ones vector $`𝟙`, so the Lagrange
basis polynomial at $`k` over the distinct eigenvalues of $`A` maps $`A` to the orthogonal
projection $`J / n` onto that line. The _Hoffman polynomial_
$`h(X) = n \prod_{\theta \ne k} (X - \theta)/(k - \theta)`, over the distinct adjacency eigenvalues
$`\theta \ne k`, therefore satisfies $`h(A) = J`. It takes the value $`n` at $`k` and vanishes at
the other eigenvalues.

## Main definitions

* {forward}`SimpleGraph.hoffmanPolynomial` of $`G` and $`k`: the polynomial
  $`n \prod_{\theta \ne k} (X - \theta)/(k - \theta)` over the distinct adjacency eigenvalues
  $`\theta \ne k` of $`G`.

## Main results

* {forward}`SimpleGraph.Connected.ones_eq_aeval_hoffmanPolynomial`: for a connected $`k`-regular
  graph, $`J = h(A)`.
* {forward}`SimpleGraph.isRegular_of_exists_aeval_eq_of_one`: a finite graph for which $`J` is a
  polynomial in $`A`, with coefficients in any commutative semiring of characteristic zero, is
  regular.
* {forward}`SimpleGraph.Connected.isRegular_iff_exists_aeval_eq_of_one`: *Hoffman's criterion*, a
  connected graph is regular if and only if $`J` is a polynomial in $`A`.

## References

* A. J. Hoffman, _On the polynomial of a graph_, Amer. Math. Monthly 70 (1963), 30–36.
* N. Biggs, _Algebraic Graph Theory_, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press (1993), Proposition 3.2 and Corollary 3.3, p. 15.
* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Springer Universitext (2012),
  Proposition 3.3.2, p. 38.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable [DecidableEq V]

/-- The *Hoffman polynomial* of {lean}`G` at {lean}`k`:
$`n \prod_{\theta \ne k} (X - \theta)/(k - \theta)`, where $`n` is the number of vertices and
$`\theta` runs over the distinct adjacency eigenvalues of {lean}`G` other than {lean}`k`. That is,
$`n` times the Lagrange basis polynomial at {lean}`k` for the distinct eigenvalues. For a connected
{lean}`k`-regular graph it maps the adjacency matrix to the all-ones matrix
({forward}`SimpleGraph.Connected.ones_eq_aeval_hoffmanPolynomial`). -/
noncomputable def hoffmanPolynomial (k : ℝ) : ℝ[X] :=
  C (Fintype.card V : ℝ) * Lagrange.basis G.adjSpectrum.toFinset id k

/-- The defining formula of the Hoffman polynomial. -/
theorem hoffmanPolynomial_def (k : ℝ) :
    G.hoffmanPolynomial k = C (Fintype.card V : ℝ) * Lagrange.basis G.adjSpectrum.toFinset id k :=
  (rfl)

/-- The Hoffman polynomial at {lean}`k` takes the value $`n` at {lean}`k`. -/
@[simp]
theorem eval_hoffmanPolynomial_self (k : ℝ) :
    (G.hoffmanPolynomial k).eval k = Fintype.card V := by
  rw [hoffmanPolynomial_def, eval_mul, eval_C, ← Lagrange.basis_insert_self,
    show eval k (Lagrange.basis (insert k G.adjSpectrum.toFinset) id k) = 1 from
      Lagrange.eval_basis_self (Set.injOn_id _) (mem_insert_self k _), mul_one]

/-- The Hoffman polynomial at {lean}`k` vanishes at every adjacency eigenvalue other than {lean}`k`.
-/
theorem eval_hoffmanPolynomial_of_mem_adjSpectrum {k θ : ℝ} (hθ : θ ∈ G.adjSpectrum)
    (hθk : θ ≠ k) : (G.hoffmanPolynomial k).eval θ = 0 := by
  rw [hoffmanPolynomial_def, eval_mul]
  exact mul_eq_zero_of_right _
    (Lagrange.eval_basis_of_ne (v := id) hθk.symm (Multiset.mem_toFinset.2 hθ))

/-- The degree of the Hoffman polynomial at {lean}`k` is the number of distinct adjacency
eigenvalues other than {lean}`k`. -/
theorem natDegree_hoffmanPolynomial (k : ℝ) :
    (G.hoffmanPolynomial k).natDegree = #(G.adjSpectrum.toFinset.erase k) := by
  rcases isEmpty_or_nonempty V with _ | _
  · -- on the empty vertex type both sides vanish: `n = 0` and the spectrum is empty
    have h : G.adjSpectrum = 0 := Multiset.card_eq_zero.1 (by simp)
    simp [hoffmanPolynomial_def, h]
  rw [hoffmanPolynomial_def, natDegree_C_mul (by simp), ← Lagrange.basis_insert_self,
    Lagrange.natDegree_basis (Set.injOn_id _) (mem_insert_self k _),
    ← card_erase_of_mem (mem_insert_self k _), erase_insert_eq_erase]

variable {G}

/-- *The Hoffman polynomial* (Biggs, Corollary 3.3). For a connected {lean}`k`-regular graph on $`n`
vertices, the all-ones matrix is $`J = n \prod_{\theta \ne k} (A - \theta I)/(k - \theta)`, the
product running over the distinct adjacency eigenvalues $`\theta \ne k`. -/
theorem Connected.ones_eq_aeval_hoffmanPolynomial (hG : G.Connected) {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    (of fun _ _ ↦ (1 : ℝ)) = aeval (G.adjMatrix ℝ) (G.hoffmanPolynomial k) := by
  have h := (G.isHermitian_adjMatrix ℝ).dotProduct_self_smul_aeval_lagrangeBasis_eq_vecMulVec
    (hG.eigenspace_adjMatrix_eq_span hk)
  rw [one_dotProduct_one, ← adjSpectrum_eq_roots_charpoly] at h
  rw [hoffmanPolynomial_def, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, h]
  ext
  simp [vecMulVec]

/-- A finite graph for which the all-ones matrix
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` is a polynomial in the adjacency
matrix $`A`, with coefficients in a commutative semiring of characteristic zero, is regular. -/
theorem isRegular_of_exists_aeval_eq_of_one {R : Type*} [CommSemiring R] [CharZero R]
    (h : ∃ p : R[X], aeval (G.adjMatrix R) p = of fun _ _ ↦ (1 : R)) :
    ∃ k, G.IsRegularOfDegree k := by
  obtain ⟨p, hp⟩ := h
  refine (G.exists_isRegularOfDegree_iff_commute_adjMatrix R).2 ?_
  simpa only [aeval_X, hp] using (Commute.all X p).map (aeval (G.adjMatrix R))

/-- *Hoffman's criterion* (Biggs, Proposition 3.2). A connected graph is regular if and only
if the all-ones matrix is a polynomial in its adjacency matrix. -/
theorem Connected.isRegular_iff_exists_aeval_eq_of_one (hG : G.Connected) :
    (∃ k, G.IsRegularOfDegree k) ↔
      ∃ p : ℝ[X], aeval (G.adjMatrix ℝ) p = of fun _ _ ↦ (1 : ℝ) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨G.hoffmanPolynomial k, (hG.ones_eq_aeval_hoffmanPolynomial hk).symm⟩,
    isRegular_of_exists_aeval_eq_of_one⟩

end SimpleGraph
