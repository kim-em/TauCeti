/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.Computability.AlgebraicCircuit.Valiant
public import TauCeti.LinearAlgebra.Matrix.HamCycleSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import TauCeti.Computability.AlgebraicCircuit.PermIndicator
import TauCeti.Algebra.MvPolynomial.Degrees
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hamiltonian cycle family is in VNP

The $`n`-th member of the Hamiltonian cycle family {forward}`TauCeti.hcFamily` over $`R` is the
Hamiltonian cycle sum {name}`Matrix.hamCycleSum` of the generic $`n \times n` matrix, whose entry in
row $`i` and column $`j` is the variable {forward_lean}`finProdFinEquiv (i, j)`, of value
$`n \cdot i + j`, among $`n \cdot n` variables. It is $`0` for $`n \le 1`, and for $`n \ge 3` its
monomials are the directed Hamiltonian cycles of the complete digraph on $`n` vertices. Over every
commutative ring this family is in Valiant's class $`\operatorname{VNP}(R)`
({forward}`TauCeti.hcFamily_mem_VNP`).

The witness in $`\operatorname{VP}(R)` encodes a Hamiltonian cycle on {forward_lean}`Fin n`,
$`n \ge 2`, by a permutation matrix. Add $`n \cdot n` variables $`e_{a t}`, read "vertex $`a` sits
at position $`t`", to the variables $`x_{a b}` of the generic matrix. The polynomial
$`\operatorname{PM} = \prod_a \sum_t e_{a t} \prod_{u \ne t} (1 - e_{a u}) \cdot \prod_t \sum_a e_{a t} \prod_{b \ne a} (1 - e_{b t})`
is, at a $`0`/$`1` matrix, $`1` if it is a permutation matrix and $`0` otherwise
({name}`Matrix.permIndicator`, {name}`Matrix.sum_permIndicator_mul`). At the permutation matrix of
$`\tau`, the polynomial $`e_{0 0} \cdot \prod_t \sum_{a, b} e_{a t} e_{b, t + 1} x_{a b}` is
$`\prod_t x_{\tau t, \tau (t + 1)}` if $`\tau 0 = 0` and $`0` otherwise, positions read modulo $`n`.
So the subset sum of their product over the $`e_{a t}` is the sum of
$`\prod_t x_{\tau t, \tau (t + 1)}` over the permutations $`\tau` fixing $`0`, which is the
Hamiltonian cycle sum by {name}`Matrix.hamCycleSum_eq_sum_finRotate`. For $`n \le 1` the witness is
$`0`. The witness has $`2 n^2` variables, total degree at most $`2 n (n + 1) + 3 n + 1`, and a
circuit with at most $`32 (n + 1)^3` gates (counted with {name}`TauCeti.computes_permIndicator`,
{name}`Finset.computes_sum` and {name}`Finset.computes_prod`), so the bound $`32 (X + 1)^3`
witnesses it in $`\operatorname{VP}(R)`.

## Main declarations

* {forward}`TauCeti.hcFamily`: the Hamiltonian cycle sums of the generic square matrices, as a
  family of polynomials.
* {forward}`TauCeti.hcFamily_mem_VNP`: over a commutative ring, the Hamiltonian cycle family is in
  $`\operatorname{VNP}(R)`.

## References

* P. Bürgisser, _Completeness classes in algebraic complexity theory_, arXiv:2406.06217v1
  (2024), §2.8, pp. 15–16, for the Hamilton cycle polynomials.
* R. Saptharishi, _A survey of lower bounds in arithmetic circuit complexity_, version 9.0.3,
  Def. 3.2, p. 27, for {forward_lean (ns := TauCeti)}`VNP`.
-/

public section

noncomputable section

open MvPolynomial Finset Equiv

namespace TauCeti

universe v

/-- The family of the Hamiltonian cycle sums of the generic square matrices: the $`n`-th member is
{name}`Matrix.hamCycleSum` of the generic $`n \times n` matrix, with its entry in row $`i` and
column $`j` renamed to the variable {forward_lean}`finProdFinEquiv (i, j)`, of value
$`n \cdot i + j`, among $`n \cdot n` variables. -/
@[expose]
def hcFamily (R : Type v) [CommSemiring R] : PolyFamily R where
  nvars n := n * n
  poly n := rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum

section CommSemiring

variable (R : Type v) [CommSemiring R]

@[simp]
theorem hcFamily_nvars (n : ℕ) : (hcFamily R).nvars n = n * n :=
  rfl

@[simp]
theorem hcFamily_poly (n : ℕ) :
    (hcFamily R).poly n =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum :=
  rfl

end CommSemiring

section Witness

variable {A : Type*} [CommRing A] {k : ℕ}

/-- The Hamiltonian cycle witness
$`\operatorname{PM}(E) \cdot (E(0, 0) \cdot \prod_t \sum_{a, b} E(a, t) \cdot E(b, t + 1) \cdot x(a, b))`
on $`k + 2` vertices, positions read modulo $`k + 2`. -/
private def hcTerm (E x : Fin (k + 2) → Fin (k + 2) → A) : A :=
  (Matrix.of E).permIndicator *
    (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b)

private theorem map_hcTerm {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (E x : Fin (k + 2) → Fin (k + 2) → A) :
    f (hcTerm E x) = hcTerm (fun a t ↦ f (E a t)) fun a b ↦ f (x a b) := by
  have hmap : (Matrix.of E).map f = Matrix.of fun a t ↦ f (E a t) :=
    Matrix.ext fun a t ↦ by simp
  rw [hcTerm, hcTerm, map_mul, RingHom.map_permIndicator, hmap]
  simp [map_prod, map_sum]

/-- Summed over the $`0`/$`1` matrices $`E`, the witness is the Hamiltonian cycle sum of {lean}`x`.
-/
private theorem sum_hcTerm (x : Fin (k + 2) → Fin (k + 2) → A) :
    ∑ T : Finset (Fin (k + 2) × Fin (k + 2)),
        hcTerm (fun a t ↦ if (a, t) ∈ T then (1 : A) else 0) x =
      Matrix.hamCycleSum (Matrix.of x) := by
  have h := Matrix.sum_permIndicator_mul fun E ↦
    E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b
  simp only [Matrix.of_apply] at h
  simp only [hcTerm]
  rw [h, ← Equiv.sum_comp (Equiv.inv _), Matrix.hamCycleSum_eq_sum_finRotate, sum_filter]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [PEquiv.toMatrix_apply, Perm.inv_def, eq_symm_apply, ite_mul, eq_comm]

variable {R : Type v} [CommRing R]

/-- The witness with input gates $`E(a, t)` and $`x(a, b)` is computed with $`32 \cdot (k + 3)^3`
gates.
-/
private theorem computes_hcTerm {V : Type*} {E x : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R}
    (hE : ∀ a t, Computes (E a t) 1) (hx : ∀ a b, Computes (x a b) 1) :
    Computes (hcTerm E x) (32 * (k + 3) ^ 3) := by
  rw [hcTerm]
  have hPM := computes_permIndicator (M := Matrix.of E) hE
  rw [Fintype.card_fin] at hPM
  have hcyc : Computes (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b)
      ((k + 2) * ((k + 2) * (6 * (k + 2) + 2) + 2) + 3) := by
    refine ((hE 0 0).mul (((univ : Finset (Fin (k + 2))).computes_prod
      (t := fun _ ↦ (k + 2) * (6 * (k + 2) + 2) + 1) fun t _ ↦ ?_).mono
        (t := (k + 2) * ((k + 2) * (6 * (k + 2) + 2) + 2) + 1) (by simp))).mono (by omega)
    refine ((univ : Finset (Fin (k + 2))).computes_sum (t := fun _ ↦ 6 * (k + 2) + 1)
      fun a _ ↦ ?_).mono (by simp)
    exact ((univ : Finset (Fin (k + 2))).computes_sum (t := fun _ ↦ 5) fun b _ ↦
      (((hE a t).mul (hE b _)).mul (hx a b))).mono
        (by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  refine (hPM.mul hcyc).mono ?_
  nlinarith [sq_nonneg k, pow_pos (Nat.succ_pos k) 3]

/-- The witness has total degree at most $`2 m (m + 1) + 3 m + 1` for $`m = k + 2` vertices when its
inputs have degree at most one. -/
private theorem totalDegree_hcTerm_le {V : Type*}
    {E x : Fin (k + 2) → Fin (k + 2) → MvPolynomial V R}
    (hE : ∀ a t, (E a t).totalDegree ≤ 1) (hx : ∀ a b, (x a b).totalDegree ≤ 1) :
    (hcTerm E x).totalDegree ≤ 2 * (k + 2) * (k + 3) + 3 * (k + 2) + 1 := by
  rw [hcTerm]
  have hPM := Matrix.totalDegree_permIndicator_le (M := Matrix.of E) hE
  rw [Fintype.card_fin] at hPM
  have hcyc : (E 0 0 * ∏ t, ∑ a, ∑ b, E a t * E b (finRotate (k + 2) t) * x a b).totalDegree ≤
      1 + (k + 2) * 3 := by
    refine (totalDegree_mul _ _).trans (add_le_add (hE 0 0) ((totalDegree_finsetProd _ _).trans
      ((sum_le_sum (g := fun _ ↦ 3) fun t _ ↦ ?_).trans (by simp))))
    refine totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦ ?_
    exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (hE a t) (hE b _))) (hx a b))
  exact (totalDegree_mul _ _).trans ((add_le_add hPM hcyc).trans (by nlinarith))

end Witness

section CommRing

variable {R : Type v} [CommRing R]

/-- The {name}`VP` witness of the Hamiltonian cycle family: $`0` for $`n \le 1`, and {name}`hcTerm`
of the variables $`e_{a t}`, the last $`n \cdot n`, and $`x_{a b}`, the first $`n \cdot n`, for
$`n \ge 2`. -/
private def hcWitness : (n : ℕ) → MvPolynomial (Fin (n * n + n * n)) R
  | 0 | 1 => 0
  | k + 2 => hcTerm (fun a t ↦ X (Fin.natAdd ((k + 2) * (k + 2)) (finProdFinEquiv (a, t))))
      fun a b ↦ X (Fin.castAdd ((k + 2) * (k + 2)) (finProdFinEquiv (a, b)))

/-- The subset sum of the witness over the variables $`e_{a t}` is the Hamiltonian cycle sum of
the generic matrix. -/
private theorem subsetSum_hcWitness (n : ℕ) :
    subsetSum (hcWitness (R := R) n) =
      rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) R).hamCycleSum := by
  match n with
  | 0 | 1 =>
    rw [Matrix.hamCycleSum_eq_zero_of_card_le_one _ (by simp), map_zero, hcWitness, map_zero]
  | k + 2 =>
    -- Push the renaming into the entries of the generic matrix.
    have hren := (rename (R := R) (finProdFinEquiv (m := k + 2) (n := k + 2))).toRingHom
      |>.map_hamCycleSum (Matrix.mvPolynomialX (Fin (k + 2)) (Fin (k + 2)) R)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hren
    rw [hren, subsetSum_apply, hcWitness]
    simp only [map_hcTerm, aeval_X, Fin.append_left, Fin.append_right]
    rw [← (finProdFinEquiv.finsetCongr).sum_comp]
    simp only [Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_apply_apply]
    rw [sum_hcTerm]
    congr 1
    ext i j
    simp

/-- The witness has $`2 n^2` variables, total degree at most $`32 (n + 1)^3`, and a circuit with
$`32 (n + 1)^3` gates. -/
private theorem hcWitness_bounds (n : ℕ) :
    n * n + n * n ≤ 32 * (n + 1) ^ 3 ∧ (hcWitness (R := R) n).totalDegree ≤ 32 * (n + 1) ^ 3 ∧
      Computes (hcWitness (R := R) n) (32 * (n + 1) ^ 3) := by
  refine ⟨by nlinarith [sq_nonneg n], ?_⟩
  match n with
  | 0 | 1 =>
    refine ⟨by simp [hcWitness], ?_⟩
    simpa [hcWitness] using (computes_C (V := Fin _) (0 : R)).mono (by norm_num)
  | k + 2 =>
    refine ⟨(totalDegree_hcTerm_le (fun _ _ ↦ totalDegree_X_le _)
      fun _ _ ↦ totalDegree_X_le _).trans (by nlinarith [sq_nonneg k]), ?_⟩
    exact computes_hcTerm (fun _ _ ↦ computes_X _) fun _ _ ↦ computes_X _

/-- *The Hamiltonian cycle polynomial is in VNP*: over every commutative ring, the family of the
Hamiltonian cycle sums of the generic $`n \times n` matrices is in Valiant's class {lean}`VNP R`. -/
theorem hcFamily_mem_VNP : hcFamily R ∈ VNP R := by
  let w : PolyFamily R := ⟨fun n ↦ n * n + n * n, hcWitness⟩
  refine mem_VNP_iff.mpr ⟨w, mem_VP_iff.mpr ⟨32 * (Polynomial.X + 1) ^ 3, fun n ↦ ?_⟩,
    fun n ↦ ⟨n * n, rfl, ?_⟩⟩
  · simpa [w] using hcWitness_bounds n
  · -- The two variable counts agree by definition, so the transport is the identity renaming.
    have hid : rename (finCongr (rfl : n * n + n * n = n * n + n * n)) (hcWitness (R := R) n) =
        hcWitness n := by
      rw [finCongr_refl, Equiv.coe_refl, rename_id_apply]
    exact (subsetSum_hcWitness n).symm.trans (congrArg subsetSum hid.symm)

end CommRing

end TauCeti
