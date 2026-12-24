/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Entries of products of matrices as sums over paths

Over a commutative semiring, the entries of a product $`F_0 \cdot \cdots \cdot F_{n-1}` of square
matrices indexed by $`X` are sums over the paths $`x_0 \to x_1 \to \cdots \to x_n` of indices of the
products $`F_0(x_0, x_1) \cdot \cdots \cdot F_{n-1}(x_{n-1}, x_n)` of entries along the path. This
file states it for a row vector $`\varphi` multiplied by the ordered product {name}`List.prod` of
{name}`List.ofFn` $`F`. It is the form in which operations evaluated along the paths of generators
of a type $`D` structure, as in
{name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix")}`TauCeti.UngradedAInfinityRightModule.matrixAct`,
become matrix products.

## Main results

* {forward}`Matrix.vecMul_prod_ofFn_apply_eq_sum`: the $`z`-entry of
  $`\varphi \mathbin{{}_{v}{*}} (F_0 \cdot \cdots \cdot F_{n-1})` is the sum, over the paths
  $`x_0 \to \cdots \to x_n = z`, of
  $`\varphi(x_0) \cdot F_0(x_0, x_1) \cdot \cdots \cdot F_{n-1}(x_{n-1}, x_n)`.
-/

public section

open scoped Matrix

namespace Matrix

variable {R X : Type*} [CommSemiring R] [Fintype X] [DecidableEq X]

/-- *A row vector times a product of matrices as a sum over paths.* The {lean}`z`-entry of
$`\varphi \mathbin{{}_{v}{*}} (F_0 \cdot \cdots \cdot F_{n-1})` is the sum, over the paths
$`x_0 \to \cdots \to x_n = z` of indices, of
$`\varphi(x_0) \cdot F_0(x_0, x_1) \cdot \cdots \cdot F_{n-1}(x_{n-1}, x_n)`. -/
theorem vecMul_prod_ofFn_apply_eq_sum {n : ℕ} (F : Fin n → Matrix X X R) (φ : X → R) (z : X) :
    (φ ᵥ* (List.ofFn F).prod) z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then φ (x 0) * ∏ l : Fin n, F l (x l.castSucc) (x l.succ) else 0 := by
  induction n generalizing z with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    simp
  | succ n ih =>
    -- Split off the last index `z` of a path, and sum its penultimate index against `F (last n)`.
    conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ X).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy]) (by simp), List.ofFn_succ',
      List.prod_concat, ← vecMul_vecMul, vecMul, dotProduct]
    simp only [ih, Finset.sum_mul, ite_mul, zero_mul, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.prod_univ_castSucc,
      Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [← Fin.castSucc_zero (n := n + 1), Fin.snoc_castSucc, mul_assoc]

end Matrix
