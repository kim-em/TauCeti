/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Darboux.Basis
public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic blocks

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space with a Darboux basis
$`b = (q_1, p_1, \ldots, q_n, p_n)` and dual coordinates $`(x_1, y_1, \ldots, x_n, y_n)`. The
*elliptic blocks* of $`b` are the $`n` harmonic oscillators

$`I_k = (x_k^2 + y_k^2) / 2`

({forward}`TauCeti.SymplecticForm.elliptic` applied to $`b`). The Hamiltonian endomorphism of $`I_k`
rotates the plane $`\operatorname{span}(q_k, p_k)`, $`q_k \mapsto -p_k` and $`p_k \mapsto q_k`, and
kills the other basis vectors
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_elliptic_apply_fst)}`IsDarbouxBasis.hamiltonianEnd_elliptic_apply_fst`,
{forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_elliptic_apply_snd)}`IsDarbouxBasis.hamiltonianEnd_elliptic_apply_snd`),
so the $`I_k` pairwise Poisson-commute
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.quadraticPoissonBracket_elliptic)}`IsDarbouxBasis.quadraticPoissonBracket_elliptic`).
The Hamiltonian endomorphism of a combination $`\sum_k c_k I_k` rotates each plane
$`\operatorname{span}(q_k, p_k)` with angular frequency $`c_k`
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_fst)}`IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_fst`,
{forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_snd)}`IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_snd`),
and these rotations determine it
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.eq_sum_smul_elliptic_of_hamiltonianEnd_apply_eq)}`IsDarbouxBasis.eq_sum_smul_elliptic_of_hamiltonianEnd_apply_eq`).
For any basis the total oscillator $`\sum_k I_k` is positive definite
({forward}`TauCeti.SymplecticForm.posDef_sum_elliptic`).

In the coordinates of $`b` such a combination is a weighted sum of squares in which $`c_k / 2` is
the weight of both $`x_k` and $`y_k`
({forward}`TauCeti.SymplecticForm.equivalent_sum_smul_elliptic`). By Sylvester's law of inertia its
negative and positive indices of inertia are twice the numbers of negative and positive $`c_k`
({forward}`TauCeti.SymplecticForm.sigNeg_sum_smul_elliptic`,
{forward}`TauCeti.SymplecticForm.sigPos_sum_smul_elliptic`); in particular both are even.

These are the elliptic blocks of Williamson's normal forms of nondegenerate rank-zero singularities
of integrable systems. That they form a nondegenerate family, in every dimension, is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Nondegenerate")}`TauCeti.SymplecticForm.IsDarbouxBasis.isNondegenerateQuadraticFamily_elliptic`,
the case of elliptic blocks on every plane of
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Nondegenerate")}`TauCeti.SymplecticForm.IsDarbouxBasis.isNondegenerateQuadraticFamily_ellipticHyperbolic`.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Section 1.8.
-/

public section

noncomputable section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- The *elliptic blocks* of a basis $`(q_1, p_1, \ldots, q_n, p_n)` of {lean}`V`, indexed as a
Darboux basis with $`q_k = b (k, 0)` and $`p_k = b (k, 1)`: the harmonic oscillators
$`I_k = (x_k^2 + y_k^2) / 2` in the dual coordinates. -/
def elliptic (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) : QuadraticForm ℝ V :=
  (2⁻¹ : ℝ) • (QuadraticMap.linMulLin (b.coord (k, 0)) (b.coord (k, 0)) +
    QuadraticMap.linMulLin (b.coord (k, 1)) (b.coord (k, 1)))

@[simp]
theorem elliptic_apply (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) (x : V) :
    elliptic b k x = (b.repr x (k, 0) ^ 2 + b.repr x (k, 1) ^ 2) / 2 := by
  simp only [elliptic, smul_apply, add_apply,
    QuadraticMap.linMulLin_apply, Basis.coord_apply, smul_eq_mul]
  ring

/-- The polar form of the elliptic block $`I_k` is $`x_k(u) x_k(v) + y_k(u) y_k(v)`. -/
theorem polar_elliptic (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) (u v : V) :
    QuadraticMap.polar (elliptic b k) u v =
      b.repr u (k, 0) * b.repr v (k, 0) + b.repr u (k, 1) * b.repr v (k, 1) := by
  simp only [QuadraticMap.polar, elliptic_apply, map_add, add_apply]
  ring

/-- The total oscillator $`\sum_k I_k = \sum_k (x_k^2 + y_k^2) / 2` is positive definite: it is half
the sum of the squares of all the coordinates. -/
theorem posDef_sum_elliptic (b : Basis (Fin n × Fin 2) ℝ V) : (∑ k, elliptic b k).PosDef := by
  intro x hx
  obtain ⟨⟨k, a⟩, hka⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    exact hx (b.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  rw [sum_apply]
  refine Finset.sum_pos' (fun j _ ↦ by rw [elliptic_apply]; positivity)
    ⟨k, Finset.mem_univ _, ?_⟩
  rw [elliptic_apply]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals positivity

/-- *Combinations of elliptic blocks are doubled weighted sums of squares.* In the coordinates
$`(x_1, y_1, \ldots, x_n, y_n)` of {lean}`b`, the combination $`\sum_k c_k I_k` is the weighted sum
of squares in which $`c_k / 2` is the weight of both $`x_k` and $`y_k`. -/
theorem equivalent_sum_smul_elliptic (b : Basis (Fin n × Fin 2) ℝ V) (c : Fin n → ℝ) :
    (∑ k, c k • elliptic b k).Equivalent
      (QuadraticMap.weightedSumSquares ℝ fun p : Fin n × Fin 2 ↦ c p.1 / 2) := by
  have h : (∑ k, c k • elliptic b k).basisRepr b =
      QuadraticMap.weightedSumSquares ℝ fun p : Fin n × Fin 2 ↦ c p.1 / 2 := by
    ext w
    rw [QuadraticMap.basisRepr_apply]
    simp only [sum_apply, smul_apply, elliptic_apply, b.repr_sum_self]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨h ▸ QuadraticMap.isometryEquivBasisRepr _ b⟩

/-- *The negative index of a combination of elliptic blocks.* The negative index of inertia of
$`\sum_k c_k I_k` is twice the number of $`k` with $`c_k < 0`. -/
theorem sigNeg_sum_smul_elliptic (b : Basis (Fin n × Fin 2) ℝ V) (c : Fin n → ℝ) :
    sigNeg (∑ k, c k • elliptic b k) = 2 * {k | c k < 0}.ncard := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (equivalent_sum_smul_elliptic b c),
    Set.ncard_setOf_fst fun k ↦ c k / 2 < 0, Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- *The positive index of a combination of elliptic blocks.* The positive index of inertia of
$`\sum_k c_k I_k` is twice the number of $`k` with $`0 < c_k`. -/
theorem sigPos_sum_smul_elliptic (b : Basis (Fin n × Fin 2) ℝ V) (c : Fin n → ℝ) :
    sigPos (∑ k, c k • elliptic b k) = 2 * {k | 0 < c k}.ncard := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (equivalent_sum_smul_elliptic b c),
    Set.ncard_setOf_fst fun k ↦ 0 < c k / 2, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V} {b : Basis (Fin n × Fin 2) ℝ V}

/-- In a Darboux basis, the Hamiltonian endomorphism of the elliptic block $`I_k` sends $`q_k` to
$`-p_k` and the other $`q_j` to $`0`. -/
theorem IsDarbouxBasis.hamiltonianEnd_elliptic_apply_fst (hb : ω.IsDarbouxBasis b)
    (k j : Fin n) :
    ω.hamiltonianEnd (elliptic b k) (b (j, 0)) = if j = k then -b (k, 1) else 0 := by
  refine ω.hamiltonianEnd_apply_eq_of_basis b fun c ↦ ?_
  rw [polar_elliptic]
  split_ifs with h
  · subst h
    simp [hb.apply_snd]
  · simp [Finsupp.single_apply, h]

/-- In a Darboux basis, the Hamiltonian endomorphism of the elliptic block $`I_k` sends $`p_k` to
$`q_k` and the other $`p_j` to $`0`. -/
theorem IsDarbouxBasis.hamiltonianEnd_elliptic_apply_snd (hb : ω.IsDarbouxBasis b)
    (k j : Fin n) :
    ω.hamiltonianEnd (elliptic b k) (b (j, 1)) = if j = k then b (k, 0) else 0 := by
  refine ω.hamiltonianEnd_apply_eq_of_basis b fun c ↦ ?_
  rw [polar_elliptic]
  split_ifs with h
  · subst h
    simp [hb.apply_fst]
  · simp [Finsupp.single_apply, h]

/-- The elliptic blocks of a Darboux basis pairwise Poisson-commute. -/
theorem IsDarbouxBasis.quadraticPoissonBracket_elliptic (hb : ω.IsDarbouxBasis b) (k l : Fin n) :
    ω.quadraticPoissonBracket (elliptic b k) (elliptic b l) = 0 := by
  rw [quadraticPoissonBracket_eq_zero_iff, Commute, SemiconjBy]
  refine b.ext fun ⟨j, a⟩ ↦ ?_
  fin_cases a <;>
    rcases eq_or_ne j k with rfl | hjk <;> rcases eq_or_ne j l with rfl | hjl <;>
    simp [hb.hamiltonianEnd_elliptic_apply_fst, hb.hamiltonianEnd_elliptic_apply_snd, *]

section Regular

variable {c : Fin n → ℝ}

/-- In a Darboux basis, the Hamiltonian endomorphism of $`\sum_k c_k I_k` sends $`q_j` to
$`-c_j p_j`. -/
theorem IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_fst (hb : ω.IsDarbouxBasis b)
    (c : Fin n → ℝ) (j : Fin n) :
    ω.hamiltonianEnd (∑ k, c k • elliptic b k) (b (j, 0)) = -c j • b (j, 1) := by
  simp [map_sum, LinearMap.sum_apply, hb.hamiltonianEnd_elliptic_apply_fst]

/-- In a Darboux basis, the Hamiltonian endomorphism of $`\sum_k c_k I_k` sends $`p_j` to
$`c_j q_j`. -/
theorem IsDarbouxBasis.hamiltonianEnd_sum_smul_elliptic_apply_snd (hb : ω.IsDarbouxBasis b)
    (c : Fin n → ℝ) (j : Fin n) :
    ω.hamiltonianEnd (∑ k, c k • elliptic b k) (b (j, 1)) = c j • b (j, 0) := by
  simp [map_sum, LinearMap.sum_apply, hb.hamiltonianEnd_elliptic_apply_snd]

/-- In a Darboux basis, a quadratic form whose Hamiltonian endomorphism rotates every plane
$`\operatorname{span}(q_k, p_k)` with angular frequency $`c_k`, $`q_k \mapsto -c_k p_k` and
$`p_k \mapsto c_k q_k`, is $`\sum_k c_k I_k`. -/
theorem IsDarbouxBasis.eq_sum_smul_elliptic_of_hamiltonianEnd_apply_eq (hb : ω.IsDarbouxBasis b)
    {R : QuadraticForm ℝ V}
    (hA : ∀ k, ω.hamiltonianEnd R (b (k, 0)) = -c k • b (k, 1) ∧
      ω.hamiltonianEnd R (b (k, 1)) = c k • b (k, 0)) :
    R = ∑ k, c k • elliptic b k := by
  refine ω.hamiltonianEnd_injective (b.ext fun ⟨k, a⟩ ↦ ?_)
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · rw [(hA k).1, hb.hamiltonianEnd_sum_smul_elliptic_apply_fst]
  · rw [(hA k).2, hb.hamiltonianEnd_sum_smul_elliptic_apply_snd]

end Regular

end TauCeti.SymplecticForm
