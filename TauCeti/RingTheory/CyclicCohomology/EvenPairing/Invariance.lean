/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RingTheory.CyclicCohomology.EvenPairing.Basic
import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Polynomial.Eval.AlgebraMap
import TauCeti.LinearAlgebra.Multilinear.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy and conjugation invariance of the even pairing

Let $`\varphi` be a cyclic cocycle of even degree on an algebra $`A`. This file shows that the value
$`\varphi(e, \ldots, e)` on an idempotent $`e`, and hence Connes' even pairing
$`\langle[e], [\varphi]\rangle`, is unchanged by moving $`e` along a polynomial path of idempotents
and by conjugating $`e` by an invertible element. These are the invariances needed before the even
pairing can descend from idempotents to $`K_0`.

The argument has three steps.

* *Infinitesimal invariance.* If $`e` is idempotent and $`y` is tangent to the idempotents at $`e`,
  that is $`e y + y e = y`, then $`\varphi(e, \ldots, y, \ldots, e) = 0` in every slot. Indeed
  $`y = x e - e x` for $`x = y e - e y`, and evaluating $`b\varphi = 0` on $`(x, e, \ldots, e)`
  gives $`\varphi(x e, e, \ldots, e) = \varphi(e x, e, \ldots, e)` in even degree; cyclicity moves
  the distinguished entry to any slot. This is
  {name}`TauCeti.apply_update_const_eq_zero_of_isIdempotentElem`, proved in
  {module}`TauCeti.RingTheory.CyclicCohomology.Cochain`.
* *Polynomial homotopy invariance.* For an idempotent $`e(X)` with coefficients in $`A`, the
  derivative of $`t \mapsto \varphi(e(t), \ldots, e(t))` is a sum of such infinitesimal terms,
  because $`e' = e e' + e' e`. By the zero-derivative principle of
  {name}`MultilinearMap.apply_eval_algebraMap_eq_of_linearDeriv_eq_zero`, it is constant.
* *Conjugation invariance.* For $`N^2 = 0` the path $`t \mapsto (1 + tN) e (1 - tN)` joins $`e` to
  $`(1 + N) e (1 - N)`. In $`2 \times 2` matrices, conjugating the corner $`e \oplus 0` by
  $`\begin{pmatrix} 0 & u \\ -u^{-1} & 0 \end{pmatrix}`, a product of three such unipotents, gives
  the corner $`0 \oplus u^{-1} e u`; matrix extension $`\varphi \# \operatorname{Tr}` recovers
  $`\varphi` on either corner.

Applied to the algebra {forward_lean}`Matrix ι ι A`, the conjugation statements cover conjugation of
idempotent matrices by invertible matrices.

## Main results

* {forward}`TauCeti.apply_const_eval_algebraMap_eq`: invariance of $`\varphi(e, \ldots, e)` along
  polynomial paths of idempotents.
* {forward}`TauCeti.apply_const_units_conj`: invariance of $`\varphi(e, \ldots, e)` under
  conjugation by a unit.
* {forward}`TauCeti.cyclicCohomology.evenPairing_eval_algebraMap_eq` and
  {forward}`TauCeti.cyclicCohomology.evenPairing_units_conj`: the corresponding invariances of the
  even pairing.
* {forward}`TauCeti.cyclicCohomology.evenPairing_matrixExtension_eq_of_mul_eq`: Murray–von Neumann
  invariance, for idempotent matrices $`e = a \cdot b` and $`f = b \cdot a` of possibly different
  sizes.

## References

* A. Connes, _Noncommutative Geometry_, Chapter III, §3.
* J.-L. Loday, _Cyclic Homology_, §8.3.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial

section Homotopy

variable {R A M : Type*} [Field R] [CharZero R] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

/-- *Polynomial homotopy invariance.* Let {lean}`φ` be a cyclic cocycle of even degree and {lean}`e`
an idempotent polynomial with coefficients in {lean}`A`. Then $`\varphi(e(t), \ldots, e(t))` does
not depend on the scalar {lean}`t`. -/
theorem apply_const_eval_algebraMap_eq {n : ℕ} (hn : Even n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M
        n)
    (hbφ : hochschildCoboundary R A M n φ = 0) {e : A[X]} (he : IsIdempotentElem e) (s t : R) :
    φ (fun _ ↦ e.eval (algebraMap R A s)) = φ (fun _ ↦ e.eval (algebraMap R A t)) := by
  refine φ.apply_eval_algebraMap_eq_of_linearDeriv_eq_zero (fun _ ↦ e) (fun r ↦ ?_) s t
  -- Differentiating `e = e * e` shows that `e′` is tangent to the idempotents at `e`.
  have hd : derivative e = derivative e * e + e * derivative e := by
    conv_lhs => rw [← he.eq]
    exact derivative_mul
  rw [MultilinearMap.linearDeriv_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  -- Evaluation at the central element `algebraMap R A r` is a ring homomorphism.
  simp only [← evalAlgebraMapRingHom_apply A r]
  refine apply_update_const_eq_zero_of_isIdempotentElem hn hφ hbφ (he.map _) ?_ k
  rw [← map_mul, ← map_mul, ← map_add, add_comm, ← hd]

/-- Conjugating an idempotent by a square-zero unipotent $`1 + N` preserves the value of an
even-degree cyclic cocycle on constant tuples. -/
private theorem apply_const_one_add_mul_mul_one_sub_eq {n : ℕ} (hn : Even n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M
        n)
    (hbφ : hochschildCoboundary R A M n φ = 0) {e N : A} (he : IsIdempotentElem e)
    (hN : N * N = 0) :
    IsIdempotentElem ((1 + N) * e * (1 - N)) ∧
      φ (fun _ ↦ (1 + N) * e * (1 - N)) = φ (fun _ ↦ e) := by
  refine ⟨he.mul_mul_of_mul_eq_one (by simp [sub_mul, mul_add, hN]), ?_⟩
  -- The polynomial path `t ↦ (1 + tN) e (1 - tN)` of idempotents joins `e` to `(1 + N) e (1 - N)`.
  have hX : C N * X * (C N * X) = (0 : A[X]) := by
    rw [(commute_X (C N)).mul_mul_mul_comm, ← C_mul, hN, C_0, zero_mul]
  have hP : IsIdempotentElem ((1 + C N * X) * C e * (1 - C N * X)) :=
    (he.map C).mul_mul_of_mul_eq_one (by simp [sub_mul, mul_add, hX])
  have h := apply_const_eval_algebraMap_eq hn hφ hbφ hP 1 0
  rw [← evalAlgebraMapRingHom_apply A, ← evalAlgebraMapRingHom_apply A] at h
  simp only [map_mul, map_add, map_sub, map_one] at h
  simpa only [evalAlgebraMapRingHom_apply, eval_C, eval_X, map_one, map_zero, mul_one, one_mul,
    mul_zero, add_zero, sub_zero] using h

/-- Conjugating an idempotent {lean}`e` to $`u^{-1} e u` by a unit {lean}`u` preserves the value of
an even-degree cyclic cocycle on constant tuples. -/
private theorem apply_const_units_conj' {n : ℕ} (hn : Even n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M
        n)
    (hbφ : hochschildCoboundary R A M n φ = 0) (u : Aˣ) {e : A} (he : IsIdempotentElem e) :
    φ (fun _ ↦ ↑u⁻¹ * e * ↑u) = φ (fun _ ↦ e) := by
  -- Pass to `2 × 2` matrices, where conjugation by `!![0, u; -u⁻¹, 0]`, a product of three
  -- square-zero unipotents, moves the corner `e ⊕ 0` to the corner `0 ⊕ u⁻¹ e u`.
  let ψ := matrixCochainExtension (Fin 2) n φ
  have hψ : ψ ∈ cyclicCochains R (Matrix (Fin 2) (Fin 2) A) M n :=
    matrixCochainExtension_mem_cyclicCochains (Fin 2) n ⟨φ, hφ⟩
  have hbψ : hochschildCoboundary R (Matrix (Fin 2) (Fin 2) A) M n ψ = 0 := by
    rw [← matrixCochainExtension_hochschildCoboundary, hbφ, map_zero]
  have hsq (i j : Fin 2) (hij : i ≠ j) (x : A) : Matrix.single i j x * Matrix.single i j x = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have hE₀ : IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) e) := by
    rw [IsIdempotentElem, Matrix.single_mul_single_same, he.eq]
  obtain ⟨hE₁, h₁⟩ := apply_const_one_add_mul_mul_one_sub_eq hn hψ hbψ hE₀
    (hsq 0 1 zero_ne_one (u : A))
  obtain ⟨hE₂, h₂⟩ := apply_const_one_add_mul_mul_one_sub_eq hn hψ hbψ hE₁
    (hsq 1 0 one_ne_zero (-(↑u⁻¹ : A)))
  obtain ⟨-, h₃⟩ := apply_const_one_add_mul_mul_one_sub_eq hn hψ hbψ hE₂
    (hsq 0 1 zero_ne_one (u : A))
  have hconj : (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (u : A)) *
      ((1 + Matrix.single (1 : Fin 2) (0 : Fin 2) (-(↑u⁻¹ : A))) *
      ((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (u : A)) *
        Matrix.single (0 : Fin 2) (0 : Fin 2) e *
          (1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (u : A))) *
      (1 - Matrix.single (1 : Fin 2) (0 : Fin 2) (-(↑u⁻¹ : A)))) *
        (1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (u : A)) =
      Matrix.single (1 : Fin 2) (1 : Fin 2) (↑u⁻¹ * e * ↑u) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, mul_add, add_mul, sub_mul,
        mul_sub, mul_assoc]
  rw [← matrixCochainExtension_single (Fin 2) (1 : Fin 2) n φ,
    ← matrixCochainExtension_single (Fin 2) (0 : Fin 2) n φ, ← hconj]
  exact h₃.trans (h₂.trans h₁)

/-- *Conjugation invariance.* Conjugating an idempotent {lean}`e` by a unit {lean}`u` preserves the
value $`\varphi(e, \ldots, e)` of a cyclic cocycle {lean}`φ` of even degree. -/
theorem apply_const_units_conj {n : ℕ} (hn : Even n)
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M
        n)
    (hbφ : hochschildCoboundary R A M n φ = 0) (u : Aˣ) {e : A} (he : IsIdempotentElem e) :
    φ (fun _ ↦ ↑u * e * ↑u⁻¹) = φ (fun _ ↦ e) := by
  simpa only [inv_inv] using apply_const_units_conj' hn hφ hbφ u⁻¹ he

namespace cyclicCohomology

/-- *Polynomial homotopy invariance of the even pairing.* For an idempotent polynomial {lean}`e`
with coefficients in {lean}`A`, the even pairing with $`e(t)` does not depend on the scalar
{lean}`t`. -/
theorem evenPairing_eval_algebraMap_eq {e : A[X]} (he : IsIdempotentElem e) (s t : R)
    (hs : IsIdempotentElem (e.eval (algebraMap R A s)))
    (ht : IsIdempotentElem (e.eval (algebraMap R A t))) (m : ℕ) :
    evenPairing (R := R) (M := M) (e.eval (algebraMap R A s)) hs m =
      evenPairing (e.eval (algebraMap R A t)) ht m := by
  ext φ
  have hb := (mem_cyclicCocycles_iff R A M).1 φ.property
  simp only [LinearMap.coe_comp, Function.comp_apply, evenPairing_mk]
  rw [apply_const_eval_algebraMap_eq (even_two_mul m) φ.val.property hb he s t]

/-- *Conjugation invariance of the even pairing.* Conjugating an idempotent by a unit does not
change its even pairing with cyclic cohomology. -/
theorem evenPairing_units_conj (u : Aˣ) {e : A} (he : IsIdempotentElem e)
    (hue : IsIdempotentElem (↑u * e * ↑u⁻¹)) (m : ℕ) :
    evenPairing (R := R) (M := M) (↑u * e * ↑u⁻¹) hue m = evenPairing e he m := by
  ext φ
  have hb := (mem_cyclicCocycles_iff R A M).1 φ.property
  simp only [LinearMap.coe_comp, Function.comp_apply, evenPairing_mk]
  rw [apply_const_units_conj (even_two_mul m) φ.val.property hb u he]

/-- *Murray–von Neumann invariance of the even pairing.* If idempotent matrices {lean}`e` and
{lean}`f`, possibly of different sizes, factor as $`e = a \cdot b` and $`f = b \cdot a` through
rectangular matrices, then they have the same even pairing with every cyclic cohomology class of
{lean}`A`. -/
theorem evenPairing_matrixExtension_eq_of_mul_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {e : Matrix ι ι A} {f : Matrix κ κ A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) {a : Matrix ι κ A} {b : Matrix κ ι A} (hab : a * b = e)
    (hba : b * a = f) (m : ℕ) (c : cyclicCohomology R A M (2 * m)) :
    evenPairing e he m (matrixExtension M ι (2 * m) c) =
      evenPairing f hf m (matrixExtension M κ (2 * m) c) := by
  -- Replacing `a` by `e * a` and `b` by `b * e` keeps both products, and makes `e ⊕ 0` and
  -- `0 ⊕ f` conjugate by the involution `!![1 - e, e * a; b * e, 1 - f]`.
  have hab' : e * a * (b * e) = e := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, hab, he.eq, he.eq]
  have hba' : b * e * (e * a) = f := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e, he.eq, ← hab, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hba, Matrix.mul_assoc, hba, hf.eq]
  have hw := Matrix.fromBlocks_one_sub_mul_self_of_mul_eq hab' hba'
    (by rw [← Matrix.mul_assoc, he.eq]) (by rw [Matrix.mul_assoc, he.eq])
  let u : (Matrix (ι ⊕ κ) (ι ⊕ κ) A)ˣ := ⟨_, _, hw, hw⟩
  have hconj : (u : Matrix (ι ⊕ κ) (ι ⊕ κ) A) * Matrix.fromBlocks e 0 0 0 *
      (↑(u⁻¹) : Matrix (ι ⊕ κ) (ι ⊕ κ) A) =
      Matrix.fromBlocks 0 0 0 f :=
    Matrix.fromBlocks_one_sub_mul_fromBlocks_mul_fromBlocks_one_sub_of_mul_eq hab' hba'
      (by rw [Matrix.mul_assoc, he.eq])
  have h0ι : IsIdempotentElem (0 : Matrix ι ι A) := .zero
  have h0κ : IsIdempotentElem (0 : Matrix κ κ A) := .zero
  have hE := he.fromBlocks_zero₁₂_zero₂₁ h0κ
  have hF := h0ι.fromBlocks_zero₁₂_zero₂₁ hf
  have h := evenPairing_units_conj (R := R) (M := M) u hE (hconj ▸ hF) m
  simp only [hconj] at h
  have h₁ := evenPairing_fromBlocks_matrixExtension he h0κ m c
  have h₂ := evenPairing_fromBlocks_matrixExtension h0ι hf m c
  rw [evenPairing_zero, LinearMap.zero_apply, add_zero] at h₁
  rw [evenPairing_zero, LinearMap.zero_apply, zero_add] at h₂
  rw [← h₁, ← h₂, h]

end cyclicCohomology

end Homotopy

end TauCeti
