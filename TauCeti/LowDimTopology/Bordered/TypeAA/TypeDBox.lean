/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD
import scripts.DocRoles

set_option doc.verso true

/-!
# The box tensor product of a type $`D` structure with a type $`AA` bimodule

Let $`M` be a type $`AA` bimodule $`{}_B M_A`, an ungraded $`A_\infty` bimodule
({name}`TauCeti.UngradedAInfinityBimodule`), and $`Q` a type $`D` structure over $`B^{mop}`. The box
tensor product $`Q \boxtimes M` is the type $`A` module over $`A` with

$`m_{n+1}(\varphi, a_1, \ldots, a_n) = \sum_k (m_{k,1,n} \otimes 1)(\delta^k_Q, \varphi, a_1, \ldots, a_n)`:

its operations twist the left action of $`M` by the coefficient matrix of $`Q`, as those of the box
tensor product $`M \boxtimes N` of {module}`TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD`
({name}`TauCeti.TypeDStructure.typeAABoxModule`) twist its right action by the coefficient matrix of
a type $`D` structure $`N` over $`A`. It is built from that construction applied to the opposite
bimodule $`{}_{A^{mop}} M_{B^{mop}}` ({name}`TauCeti.UngradedAInfinityBimodule.op`), whose box
tensor product with $`Q` is a module over $`A^{mopmop}`, read over $`A` through
{name}`AlgEquiv.opOp` ({name}`TauCeti.UngradedAInfinityRightModule.restrictScalars`). It needs $`Q`
to be bounded or, for each number of right inputs, the operations of $`M` to vanish from some number
of left inputs on.

## Main definitions

* {forward}`TauCeti.TypeDStructure.boxTypeAAModule`: the box tensor product $`Q \boxtimes M` of a
  type $`D` structure with a type $`AA` bimodule, a type $`A` module over $`A`.

## Main results

* {forward}`TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`: the operations of
  $`Q \boxtimes M` as sums over the paths of $`Q`.
* {forward}`TauCeti.TypeDStructure.boxTypeAAModule_act_eq_zero`: $`Q \boxtimes M` has no operation
  with $`n` inputs from $`A` when $`M` has none with $`n` right inputs.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type $`AA` bimodules with type $`D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S' : Type*} {ιB : S' → Bᵐᵒᵖ}
  {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The differential {lean}`op ∘ (op ∘ dA ∘ unop) ∘ unop` of $`A^{mopmop}` is {lean}`dA` read
through {name}`AlgEquiv.opOp`. -/
private theorem conj_conj_opOp (dA : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj dA) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (dA a) := by
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, unop_op]

/-- *The box tensor product of a type $`D` structure with a type $`AA` bimodule.* Let {lean}`M` be a
type $`AA` bimodule $`{}_B M_A` and {lean}`Q` a type $`D` structure over $`B^{mop}`, and suppose
that {lean}`Q` is bounded or that, for each number of right inputs, the operations of {lean}`M`
vanish from some number of left inputs on. Then the row vectors $`Y \to M` form an $`A_\infty` right
module $`Q \boxtimes M` over {lean}`A`, with
$`m_{n+1}(\varphi, a_1, \ldots, a_n) = \sum_k (m_{k,1,n} \otimes 1)(\delta^k_Q, \varphi, a_1, \ldots, a_n)`,
the coefficients of {lean}`Q` read in reverse and unopposed
({forward}`TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`). It is the box tensor product
{name}`TauCeti.TypeDStructure.typeAABoxModule` of {lean}`Q` with the opposite bimodule
$`{}_{A^{mop}} M_{B^{mop}}`, a module over $`A^{mopmop}`, read over {lean}`A`. -/
noncomputable def boxTypeAAModule (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) :
    UngradedAInfinityRightModule dA (Y → M) :=
  (Q.typeAABoxModule Mm.op (h.imp_right fun h j => (h j).imp fun _ hK n hn =>
    Mm.op_act_eq_zero (hK n hn))).restrictScalars (AlgEquiv.opOp R A).toAlgHom
      (conj_conj_opOp dA)

/-- The operation $`m_{n+1}(\cdot, a_1, \ldots, a_n)` of $`Q \boxtimes M` is the operation of the
box tensor product of {lean}`Q` with the opposite bimodule on the left inputs
$`op a_n, \ldots, op a_1`. -/
@[simp]
theorem boxTypeAAModule_act (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) (n : ℕ) (a : Fin n → A) :
    (Q.boxTypeAAModule Mm h).act n a =
      Q.typeAABoxAct Mm.op n fun l => op (a (Fin.rev l)) := by
  simp only [boxTypeAAModule, UngradedAInfinityRightModule.restrictScalars_act,
    typeAABoxModule_act, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- *The operations of $`Q \boxtimes M` as sums over paths.* When the operations of the matrix
bimodule of the opposite bimodule vanish along the coefficient matrix of {lean}`Q` for $`k \ge K`,
the {lean}`z`-component of $`m_{n+1}(\varphi, a_1, \ldots, a_n)` is the sum, over the paths
$`y_0 \to \cdots \to y_k = z` of length $`k < K`, of
$`m_{k,1,n}(\operatorname{unop}(\delta_{k-1}), \ldots, \operatorname{unop}(\delta_0), \varphi(y_0), a_1, \ldots, a_n)`,
where $`\delta_l = \delta y_l y_{l+1}` are the coefficients of {lean}`Q` along the path. -/
theorem boxTypeAAModule_act_apply_eq_sum (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ c : Fin n → Aᵐᵒᵖ, (Mm.op.matrixAct Y n k c fun _ => Q.coeff) = 0)
    (a : Fin n → A) (φ : Y → M) (z : Y) :
    (Q.boxTypeAAModule Mm h).act n a φ z = ∑ k ∈ range K, ∑ y : Fin (k + 1) → Y,
      if y (Fin.last k) = z then
        Mm.act k n (fun l => unop (Q.coeff (y (Fin.rev l).castSucc) (y (Fin.rev l).succ))) a
          (φ (y 0))
      else 0 := by
  rw [boxTypeAAModule_act, Q.typeAABoxAct_apply_eq_sum Mm.op hK]
  simp only [UngradedAInfinityBimodule.op_act, Fin.rev_rev, unop_op]

/-- The box tensor product $`Q \boxtimes M` has no operation with {lean}`n` inputs from {lean}`A`
when {lean}`M` has none with {lean}`n` right inputs. -/
theorem boxTypeAAModule_act_eq_zero (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n : ℕ}
    (hn : ∀ k, Mm.act k n = 0) : (Q.boxTypeAAModule Mm h).act n = 0 := by
  refine MultilinearMap.ext fun a => ?_
  rw [boxTypeAAModule_act, Q.typeAABoxAct_eq_zero Mm.op (K := 0) (fun k _ c => by
    rw [Mm.op.matrixAct_eq_zero_of_act_eq_zero Y (Mm.op_act_eq_zero (hn k)),
      zero_apply, zero_apply]) fun k hk => absurd hk k.not_lt_zero, zero_apply, zero_apply]

end TypeDStructure

end TauCeti
